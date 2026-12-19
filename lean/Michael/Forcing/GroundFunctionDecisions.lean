module

public import Michael.Forcing.GroundDecisionSurjection

/-! # Decision tables for functions between checked sets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p A B : M} {G : Set M}

def forcingOrder.forcesFunction (ho : forcingOrder P R t) (p : M) (f : GroundName P)
    (A B : M) : Prop :=
  groundForces P R (functionGraphF (0 : Fin 3) 1 2) p
    ![f.val,(ho.check A).val,(ho.check B).val]

theorem GroundGeneric.function_iff (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (f : GroundName P) (A B : M) :
    functionGraph (hg.interpret ho.preorder f) (hg.embed ho A) (hg.embed ho B) ↔
      ∃ p ∈ G, ho.forcesFunction p f A B := by
  let v : Fin 3 → GroundName P := ![f,ho.check A,ho.check B]
  have he : Subtype.val ∘ v = ![f.val,(ho.check A).val,(ho.check B).val] := by
    funext j
    fin_cases j <;> rfl
  have h := hg.truth ho.preorder (functionGraphF (0 : Fin 3) 1 2) v
  rw [realize_functionGraph,he] at h
  exact h

variable [Countable M]

theorem forcingOrder.forcesFunction.table {ho : forcingOrder P R t}
    {f : GroundName P} (h : ho.forcesFunction p f A B) :
    ∃ W, groundDecisionTable R p A B W ∧
      ∀ q, belongs q P → ∀ x, belongs x A → ∀ y, belongs y B →
        (atomLookup W q x y ↔ ho.decidesValue q f x y) := by
  obtain ⟨V,hV⟩ := ground_union₂ A B
  have hAV : isSubset A V := fun x hx => (hV x).mpr (.inl hx)
  have hBV : isSubset B V := fun x hx => (hV x).mpr (.inr hx)
  obtain ⟨W,hw⟩ := ho.decision_values f V
  have he (q : M) (hq : belongs q P) (x : M) (hx : belongs x A)
      (y : M) (hy : belongs y B) := hw q hq x (hAV x hx) y (hBV y hy)
  have realize {G : Set M} (hg : GroundGeneric P R G) (hp : p ∈ G) :=
    (hg.function_iff ho f A B).mpr ⟨p,hp,h⟩
  refine ⟨W,?_,he⟩
  intro x hx
  constructor
  · rintro q y r z ⟨hqp,hy,hqy⟩ ⟨hrp,hz,hrz⟩ ⟨s,hsq,hsr⟩
    obtain ⟨G,hsG,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hsq).1
    have hq := hg.upward hsG hsq
    have hr := hg.upward hsG hsr
    have hf := realize hg (hg.upward hq hqp)
    have hy' := (hg.value_iff ho f x y).mpr
      ⟨q,hq,(he q (hg.domain hq) x hx y hy).mp hqy⟩
    have hz' := (hg.value_iff ho f x z).mpr
      ⟨r,hr,(he r (hg.domain hr) x hx z hz).mp hrz⟩
    exact hg.embed_injective ho (hf.single ((hg.embed_mem ho x A).mpr hx) hy' hz')
  · intro q hqp
    obtain ⟨G,hq,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hqp).1
    have hf := realize hg (hg.upward hq hqp)
    obtain ⟨b,hb,hxb,_⟩ := hf.2 _ ((hg.embed_mem ho x A).mpr hx)
    obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho b B).mp hb
    obtain ⟨r,hr,hvalue⟩ := (hg.value_iff ho f x y).mp hxb
    obtain ⟨s,hs,hsq,hsr⟩ := hg.directed hq hr
    have hval : ho.decidesValue s f x y :=
      groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
        (v := ![f.val,(ho.check x).val,(ho.check y).val]) hvalue ho.preorder hsr
    exact ⟨s,y,hsq,ho.2.2.1 _ _ _ hsq hqp,hy,(he s (hg.domain hs) x hx y hy).mpr hval⟩

end Michael.Internal
