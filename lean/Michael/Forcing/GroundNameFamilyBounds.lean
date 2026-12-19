module

public import Michael.Forcing.GroundBoundedNameValues

/-! # A common old ordinal bound for all values in a named family -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundNameFamilyBound (P R t b Y O : M) : Prop :=
  functionOn O Y ∧ ∀ i y, graphAt O i y → groundName P y ∧
    ∃ k, checkedName P t b k ∧ groundForceMem P R t y k

def groundNameFamilyBoundF (P R t b Y O : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc
  let k := Fin.last (n+2)
  functionOnF O Y ⊓ allQ (allQ (impQ
    (graphAtF O.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundNameF P.castSucc.castSucc (Fin.last (n+1)) ⊓ exQ
      (checkedNameF (l P) (l t) (l b) k ⊓ groundForceMemF (l P) (l R) (l t) y k))))

theorem realize_groundNameFamilyBound (P R t b Y O : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundNameFamilyBoundF P R t b Y O).Realize e v ↔
      groundNameFamilyBound (v P) (v R) (v t) (v b) (v Y) (v O) := by
  simp only [groundNameFamilyBoundF,groundNameFamilyBound,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_functionOn,realize_groundName,realize_graphAt,
    realize_checkedName,realize_groundForceMem,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t b Y O N K κ : M}

theorem groundNameFamilyBound.mem (h : groundNameFamilyBound P R t b Y O)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G)
    {i y : M} (hiy : graphAt O i y) :
    belongs (hg.interpret ho.preorder ⟨y,(h.2 i y hiy).1⟩) (hg.embed ho b) := by
  obtain ⟨_,k,hk,hmem⟩ := h.2 i y hiy
  have ek : k = (ho.check b).val := hk.unique (ho.checked b)
  subst k
  exact (hg.interpret_mem ho.preorder _ (ho.check b)).mpr ⟨t,hg.top_mem ho,hmem⟩

theorem groundNameFamilyBound.subset (h : groundNameFamilyBound P R t b Y O)
    (ho : forcingOrder P R t) (hb : ordinalSet b)
    {G : Set M} (hg : GroundGeneric P R G) {i y : M} (hiy : graphAt O i y) :
    isSubset (hg.interpret ho.preorder ⟨y,(h.2 i y hiy).1⟩) (hg.embed ho b) := by
  exact ((hg.embed_ordinal ho b).mpr hb).1 _ (h.mem ho hg hiy)

theorem groundBoundedNameFamily.bound [Countable M] {r : GroundName P}
    (ho : forcingOrder P R t)
    (h : groundBoundedNameFamily P R t (ho.check κ).val r.val Y N O)
    (hn : ∀ i x, graphAt N i x → groundName P x)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) (hY : embeds Y K)
    (hc : groundChainBound P R K) :
    ∃ b, belongs b κ ∧ groundNameFamilyBound P R t b Y O := by
  obtain ⟨a,ha⟩ := ho.family_evaluation h.1 (fun i y hy => (h.2 i y hy).1)
  obtain ⟨b,hb,hbound⟩ := (h.range ho hn ha).bounded_range ho.2.2.2.1 hc hκ hk hY
  refine ⟨b,hb,h.1,?_⟩
  intro i y hiy
  have hyn := (h.2 i y hiy).1
  refine ⟨hyn,(ho.check b).val,ho.checked b,?_⟩
  let v : Fin 2 → GroundName P := ![⟨y,hyn⟩,ho.check b]
  have he : Subtype.val ∘ v = ![y,(ho.check b).val] := by
    funext j; fin_cases j <;> rfl
  change groundForces P R (belongsF (0 : Fin 2) 1) t ![y,(ho.check b).val]
  rw [← he]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v).mpr
  intro G hg _
  apply (realize_belongs _ _ _ _).mpr
  have hf := (hg.function_iff ho ⟨a,ha.2.2.1⟩ Y b).mpr ⟨t,hg.top_mem ho,hbound⟩
  exact hf.value ((hg.embed_mem ho i Y).mpr (h.1.domain hiy)) (ha.value ho hg hiy)

end Michael.Internal
