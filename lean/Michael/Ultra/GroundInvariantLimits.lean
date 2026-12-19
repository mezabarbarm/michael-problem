module

public import Michael.Ultra.GroundInvariant

/-!
# Accumulation of previously chosen families of rules

The initial set A is always included. Each entry is countable and
contains all earlier entries. The accumulated set stays countable at
countable stages, and the invariant survives even at the final union.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w H A F i B C : M}

def groundUltraGood (Ω w H A B : M) : Prop :=
  isSubset A B ∧ isSubset B H ∧ groundUltraInvariant Ω w B

def groundUltraGoodF (Ω w H A B : Fin n) : Code n :=
  isSubsetF A B ⊓ (isSubsetF B H ⊓ groundUltraInvariantF Ω w B)

theorem realize_groundUltraGood (Ω w H A B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraGoodF Ω w H A B).Realize a v ↔
      groundUltraGood (v Ω) (v w) (v H) (v A) (v B) := by
  simp only [groundUltraGoodF,groundUltraGood,BoundedFormula.realize_inf,
    realize_isSubset,realize_groundUltraInvariant]

def groundUltraValid (Ω w H A F i B : M) : Prop :=
  groundUltraGood Ω w H A B ∧ embeds B w ∧
    ∀ j, belongs j i → ∀ D, graphAt F j D → isSubset D B

def groundUltraValidF (Ω w H A F i B : Fin n) : Code n :=
  let j := (Fin.last n).castSucc
  let D := Fin.last (n+1)
  groundUltraGoodF Ω w H A B ⊓ (embedsF B w ⊓ allQ (impQ (belongsF (Fin.last n) i.castSucc)
    (allQ (impQ (graphAtF F.castSucc.castSucc j D) (isSubsetF D B.castSucc.castSucc)))))

theorem realize_groundUltraValid (Ω w H A F i B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraValidF Ω w H A F i B).Realize a v ↔
      groundUltraValid (v Ω) (v w) (v H) (v A) (v F) (v i) (v B) := by
  simp only [groundUltraValidF,groundUltraValid,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundUltraGood,
    realize_embeds,realize_belongs,realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraPast (F A C : M) : Prop :=
  ∀ x, belongs x C ↔ belongs x A ∨ ∃ j B, graphAt F j B ∧ belongs x B

def groundUltraPastF (F A C : Fin n) : Code n :=
  let x := Fin.last n
  let j := (Fin.last (n+1)).castSucc
  let B := Fin.last (n+2)
  allQ (iffQ (belongsF x C.castSucc) (belongsF x A.castSucc ⊔
    exQ (exQ (graphAtF F.castSucc.castSucc.castSucc j B ⊓ belongsF x.castSucc.castSucc B))))

theorem realize_groundUltraPast (F A C : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraPastF F A C).Realize a v ↔ groundUltraPast (v F) (v A) (v C) := by
  simp only [groundUltraPastF,groundUltraPast,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_sup,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_ultra_past (hf : functionOn F i) (A : M) : ∃! C, groundUltraPast F A C := by
  obtain ⟨X,hX,_⟩ := hf.range
  obtain ⟨D,hd⟩ := ground_union X
  obtain ⟨C,hc⟩ := ground_union₂ A D
  have h : groundUltraPast F A C := by
    intro x
    refine (hc x).trans (or_congr Iff.rfl ((hd x).trans ⟨?_,?_⟩))
    · rintro ⟨B,hB,hx⟩
      obtain ⟨j,hj⟩ := (hX B).mp hB
      exact ⟨j,B,hj,hx⟩
    · rintro ⟨j,B,hj,hx⟩
      exact ⟨B,(hX B).mpr ⟨j,hj⟩,hx⟩
  exact ⟨C,h,fun _ h' => extensionality fun x => (h' x).trans (h x).symm⟩

theorem groundUltraPast.good (hc : groundUltraPast F A C)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ha : groundUltraGood Ω w H A A) (hf : functionOn F i) (hi : ordinalSet i)
    (hv : ∀ j B, graphAt F j B → groundUltraValid Ω w H A F j B) :
    groundUltraGood Ω w H A C := by
  refine ⟨fun x hx => (hc x).mpr (.inl hx),?_,?_⟩
  · intro x hx
    rcases (hc x).mp hx with h | ⟨j,B,hj,hx⟩
    · exact ha.2.1 x h
    · exact (hv j B hj).1.2.1 x hx
  by_cases he : ∃ j B, graphAt F j B
  · obtain ⟨j,B,hj⟩ := he
    obtain ⟨X,hX,_⟩ := hf.range
    have hu : unionSet C X := by
      intro x
      constructor
      · intro hx
        rcases (hc x).mp hx with hx|⟨k,D,hk,hx⟩
        · exact ⟨B,(hX B).mpr ⟨j,hj⟩,(hv j B hj).1.1 _ hx⟩
        · exact ⟨D,(hX D).mpr ⟨k,hk⟩,hx⟩
      · rintro ⟨D,hD,hx⟩
        obtain ⟨k,hk⟩ := (hX D).mp hD
        exact (hc x).mpr (.inr ⟨k,D,hk,hx⟩)
    apply groundUltraInvariant.directed hw hΩ hu
    · intro D hD
      obtain ⟨k,hk⟩ := (hX D).mp hD
      exact (hv k D hk).1.2.2
    · intro D hD E hE
      obtain ⟨k,hk⟩ := (hX D).mp hD
      obtain ⟨l,hl⟩ := (hX E).mp hE
      rcases ground_ordinal_compare (hi.member (hf.domain hk)) (hi.member (hf.domain hl)) with h|rfl|h
      · exact ⟨E,hE,(hv l E hl).2.2 k h D hk,fun _ => id⟩
      · obtain rfl := hf.single hk hl
        exact ⟨D,hD,fun _ => id,fun _ => id⟩
      · exact ⟨D,hD,fun _ => id,(hv k D hk).2.2 l h E hl⟩
  · have h : C = A := by
      apply extensionality
      intro x
      refine (hc x).trans ⟨fun h => h.resolve_right ?_,Or.inl⟩
      rintro ⟨j,B,hj,_⟩
      exact he ⟨j,B,hj⟩
    exact h.symm ▸ ha.2.2

theorem groundUltraPast.small (hc : groundUltraPast F A C) (hw : omegaSet w)
    (ha : embeds A w) (hf : functionOn F i) (hi : embeds i w)
    (hv : ∀ j B, graphAt F j B → embeds B w) : embeds C w := by
  obtain ⟨X,hX,_⟩ := hf.range
  obtain ⟨D,hd⟩ := ground_union X
  have hdw : embeds D w := by
    apply embeds_indexed_union_omega hw hi hf (fun j _ B => hv j B)
    intro x hx
    obtain ⟨B,hB,hx⟩ := (hd x).mp hx
    obtain ⟨j,hj⟩ := (hX B).mp hB
    exact ⟨j,hf.domain hj,B,hj,hx⟩
  apply embeds_union_omega hw ha hdw
  intro x hx
  rcases (hc x).mp hx with h|⟨j,B,hj,hx⟩
  · exact .inl h
  · exact .inr ((hd x).mpr ⟨B,(hX B).mpr ⟨j,hj⟩,hx⟩)

end Michael.Internal
