module

public import Michael.Forcing.GroundRegularGraphs

/-! # The internal inclusion order on a family of sets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R X Y t : M}

def groundInclusionOrder (P R : M) : Prop :=
  ∀ a, belongs a R ↔ ∃ X, belongs X P ∧ ∃ Y, belongs Y P ∧ isSubset X Y ∧ pairCode a X Y

def groundInclusionOrderF (P R : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let X := (Fin.last (n+1)).castSucc
  let Y := Fin.last (n+2)
  allQ (iffQ (belongsF (Fin.last n) R.castSucc)
    (exQ (belongsF (Fin.last (n+1)) P.castSucc.castSucc ⊓
      exQ (belongsF Y (l P) ⊓ (isSubsetF X Y ⊓
        pairCodeF (Fin.last n).castSucc.castSucc X Y)))))

theorem realize_groundInclusionOrder (P R : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundInclusionOrderF P R).Realize a v ↔ groundInclusionOrder (v P) (v R) := by
  simp only [groundInclusionOrderF,groundInclusionOrder,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_pairCode,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_inclusion_order (P : M) : ∃! R, groundInclusionOrder P R := by
  obtain ⟨R,hr⟩ := ground_graph P P (isSubsetF 0 1) (default : Fin 0 → M)
  simp only [realize_isSubset] at hr
  have h : groundInclusionOrder P R := hr
  exact ⟨R,h,fun _ h' => extensionality fun a => (h' a).trans (h a).symm⟩

theorem groundInclusionOrder.at_iff (h : groundInclusionOrder P R) (X Y : M) :
    graphAt R X Y ↔ belongs X P ∧ belongs Y P ∧ isSubset X Y := by
  constructor
  · rintro ⟨z,hz,hpair⟩
    obtain ⟨_,hx,_,hy,hxy,hpair'⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact ⟨hx,hy,hxy⟩
  · rintro ⟨hx,hy,hxy⟩
    obtain ⟨z,hz⟩ := pairCode_exists X Y
    exact ⟨z,(h z).mpr ⟨X,hx,Y,hy,hxy,hz⟩,hz⟩

theorem groundInclusionOrder.forcing (h : groundInclusionOrder P R) (ht : belongs t P)
    (htop : ∀ X, belongs X P → isSubset X t) : forcingOrder P R t := by
  refine ⟨fun X hx => (h.at_iff X X).mpr ⟨hx,hx,fun _ => id⟩,?_,?_,ht,
    fun X hx => (h.at_iff X t).mpr ⟨hx,ht,htop X hx⟩⟩
  · intro X Y hxy
    obtain ⟨hx,hy,_⟩ := (h.at_iff X Y).mp hxy
    exact ⟨hx,hy⟩
  · intro X Y Z hxy hyz
    obtain ⟨hx,_,hxy⟩ := (h.at_iff X Y).mp hxy
    obtain ⟨_,hz,hyz⟩ := (h.at_iff Y Z).mp hyz
    exact (h.at_iff X Z).mpr ⟨hx,hz,fun a ha => hyz a (hxy a ha)⟩

theorem groundInclusionOrder.antisymm (h : groundInclusionOrder P R)
    (hxy : graphAt R X Y) (hyx : graphAt R Y X) : X = Y :=
  extensionality fun z => ⟨((h.at_iff X Y).mp hxy).2.2 z,
    ((h.at_iff Y X).mp hyx).2.2 z⟩

theorem groundInclusionOrder.order (h : groundInclusionOrder P R) (ht : belongs t P)
    (htop : ∀ X, belongs X P → isSubset X t) : forcingOrder P R t :=
  h.forcing ht htop

end Michael.Internal
