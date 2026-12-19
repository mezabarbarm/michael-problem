module

public import Michael.Forcing.Injections

/-!
# Boolean-valued ultrafilters on a checked set

A subset of a checked index set E is coded by its membership vector
E → C. A family is centered when every finite meet is forced inhabited.
Maximize a family of vectors closed under finite meets and take the meet
of their intersection values with a test vector. The resulting operator
preserves finite Boolean operations and all constant vectors.
-/

@[expose] public section

open Set

namespace Michael.Ultra

variable {E C : Type} [CompleteBooleanAlgebra C]

/-- Boolean values of membership in an ultrafilter on a checked domain. -/
structure BooleanFilter (E C : Type) [CompleteBooleanAlgebra C] where
  mem : (E → C) → C
  const : ∀ r, mem (fun _ => r) = r
  meet : ∀ x y, mem (x ⊓ y) = mem x ⊓ mem y
  compl : ∀ x, mem xᶜ = (mem x)ᶜ

namespace BooleanFilter

instance : CoeFun (BooleanFilter E C) (fun _ => (E → C) → C) := ⟨mem⟩

theorem mono (U : BooleanFilter E C) : Monotone U := by
  intro x y h
  exact inf_eq_left.mp ((U.meet x y).symm.trans (congrArg U (inf_eq_left.mpr h)))

theorem local_mono (U : BooleanFilter E C) {r : C} {x y : E → C}
    (h : ∀ e, r ⊓ x e ≤ y e) : r ⊓ U x ≤ U y := by
  have he : (fun _ : E => r) ⊓ x ≤ y := h
  have hs := U.mono he
  rwa [U.meet,U.const] at hs

theorem join (U : BooleanFilter E C) (x y : E → C) :
    U (x ⊔ y) = U x ⊔ U y := by
  rw [← compl_compl (x ⊔ y),compl_sup,U.compl,U.meet,U.compl,U.compl,compl_inf,
    compl_compl,compl_compl]

theorem top (U : BooleanFilter E C) : U ⊤ = ⊤ := U.const _
theorem bot (U : BooleanFilter E C) : U ⊥ = ⊥ := U.const _

/-- The meet is computed pointwise. -/
def Centered (A : Set (E → C)) : Prop :=
  ∀ F : Finset (E → C), (F : Set (E → C)) ⊆ A → (⨆ e, (F.inf id) e) = ⊤

structure Base (A : Set (E → C)) : Prop where
  unit : ⊤ ∈ A
  meet : ∀ x ∈ A, ∀ y ∈ A, x ⊓ y ∈ A
  inhabited : ∀ x ∈ A, (⨆ e, x e) = ⊤

variable {A : Set (E → C)}

theorem Centered.base (h : Centered A) :
    ∃ F : Set (E → C), A ⊆ F ∧ Base F := by
  classical
  let F := {x | ∃ D : Finset (E → C), (D : Set (E → C)) ⊆ A ∧ x = D.inf id}
  refine ⟨F,?_,⟨⟨∅,by simp,by simp⟩,?_,?_⟩⟩
  · exact fun x hx => ⟨{x},by simpa using hx,by simp⟩
  · rintro _ ⟨D,hD,rfl⟩ _ ⟨G,hG,rfl⟩
    exact ⟨D ∪ G,by rw [Finset.coe_union]; exact union_subset hD hG,Finset.inf_union.symm⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact h D hD

theorem Base.maximal (h : Base A) :
    ∃ F : Set (E → C), A ⊆ F ∧ Maximal Base F := by
  apply zorn_subset_nonempty {F | Base F} _ A h
  intro K hK hchain hn
  obtain ⟨F,hF⟩ := hn
  refine ⟨⋃₀ K,⟨mem_sUnion.mpr ⟨F,hF,(show Base F from hK hF).unit⟩,?_,?_⟩,
    fun _ hi => subset_sUnion_of_mem hi⟩
  · intro x hx y hy
    obtain ⟨X,hX,hx⟩ := mem_sUnion.mp hx
    obtain ⟨Y,hY,hy⟩ := mem_sUnion.mp hy
    obtain ⟨Z,hZ,hXZ,hYZ⟩ := hchain.directedOn X hX Y hY
    exact mem_sUnion.mpr ⟨Z,hZ,(show Base Z from hK hZ).meet _ (hXZ hx) _ (hYZ hy)⟩
  · intro x hx
    obtain ⟨X,hX,hx⟩ := mem_sUnion.mp hx
    exact (show Base X from hK hX).inhabited x hx

theorem maximal_add (h : Maximal Base A) (v : E → C)
    (hv : ∀ x ∈ A, (⨆ e, x e ⊓ v e) = ⊤) : v ∈ A := by
  let B := A ∪ {y | ∃ x ∈ A, y = x ⊓ v}
  have hb : Base B := by
    refine ⟨Or.inl h.1.unit,?_,?_⟩
    · rintro x (hx|⟨x,hx,rfl⟩) y (hy|⟨y,hy,rfl⟩)
      · exact Or.inl (h.1.meet _ hx _ hy)
      · exact Or.inr ⟨_,h.1.meet _ hx _ hy,(inf_assoc _ _ _).symm⟩
      · exact Or.inr ⟨_,h.1.meet _ hx _ hy,inf_right_comm _ _ _⟩
      · exact Or.inr ⟨_,h.1.meet _ hx _ hy,by rw [inf_inf_inf_comm,inf_idem]⟩
    · rintro _ (hx|⟨x,hx,rfl⟩)
      · exact h.1.inhabited _ hx
      · exact hv x hx
  exact h.2 hb subset_union_left (show v ∈ B from Or.inr ⟨⊤,h.1.unit,(top_inf_eq v).symm⟩)

noncomputable def test (A : Set (E → C)) (v : E → C) : C :=
  ⨅ x : A, ⨆ e, x.val e ⊓ v e

theorem test_le (v : E → C) {x : E → C} (hx : x ∈ A) :
    test A v ≤ ⨆ e, x e ⊓ v e :=
  iInf_le_of_le (⟨x,hx⟩ : A) le_rfl

theorem test_mono {x y : E → C} (h : x ≤ y) : test A x ≤ test A y :=
  iInf_mono fun _ => iSup_mono fun e => inf_le_inf le_rfl (h e)

theorem test_const (h : Base A) (r : C) : test A (fun _ => r) = r := by
  apply le_antisymm ((test_le _ h.unit).trans (iSup_le fun _ => inf_le_right))
  apply le_iInf
  intro x
  rw [← iSup_inf_eq,h.inhabited x.val x.property,top_inf_eq]

theorem test_decides (h : Base A) (v : E → C) : test A v ⊔ test A vᶜ = ⊤ := by
  apply top_unique
  rw [test,test,iInf_sup_eq]
  apply le_iInf
  intro x
  rw [sup_iInf_eq]
  apply le_iInf
  intro y
  rw [← h.inhabited _ (h.meet _ x.property _ y.property),← iSup_sup_eq]
  apply iSup_mono
  intro e
  rw [Pi.inf_apply,Pi.compl_apply,← inf_top_eq (x.val e ⊓ y.val e),
    ← sup_compl_eq_top (x := v e),inf_sup_left]
  exact sup_le_sup (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)

theorem conditional_mem (h : Maximal Base A) (v : E → C) :
    (fun e => v e ⊔ (test A v)ᶜ) ∈ A := by
  apply maximal_add h
  intro x hx
  simp only [inf_sup_left,iSup_sup_eq,← iSup_inf_eq,h.1.inhabited _ hx,top_inf_eq]
  apply top_unique
  rw [← sup_compl_eq_top (x := test A v)]
  exact sup_le_sup (test_le v hx) le_rfl

theorem test_meet (h : Maximal Base A) (v w : E → C) :
    test A (v ⊓ w) = test A v ⊓ test A w := by
  apply le_antisymm (le_inf (test_mono inf_le_left) (test_mono inf_le_right))
  apply le_iInf
  intro x
  have hx := h.1.meet _ x.property _ (conditional_mem h v)
  apply (inf_le_inf le_rfl (test_le w hx)).trans
  rw [inf_iSup_eq]
  apply iSup_mono
  intro e
  simp only [Pi.inf_apply]
  have hv : test A v ⊓ (v e ⊔ (test A v)ᶜ) ≤ v e := by
    rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq]
    exact inf_le_right
  exact le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
    (le_inf ((inf_le_inf le_rfl (inf_le_left.trans inf_le_right)).trans hv)
      (inf_le_right.trans inf_le_right))

noncomputable def ofMaximal (h : Maximal Base A) : BooleanFilter E C where
  mem := test A
  const := test_const h.1
  meet := test_meet h
  compl v := by
    apply Eq.symm
    apply compl_unique _ (test_decides h.1 v)
    rw [← test_meet h,inf_compl_eq_bot]
    exact test_const h.1 ⊥

theorem extend (h : Centered A) :
    ∃ U : BooleanFilter E C, ∀ x ∈ A, U x = ⊤ := by
  obtain ⟨F,hAF,hF⟩ := h.base
  obtain ⟨G,hFG,hG⟩ := hF.maximal
  refine ⟨ofMaximal hG, fun x hx => top_unique ?_⟩
  apply le_iInf
  intro y
  exact (hG.1.inhabited _ (hG.1.meet _ y.property _ (hFG (hAF hx)))).ge

end BooleanFilter
end Michael.Ultra
