module

public import Michael.Forcing.GroundImageCardinality

/-! # Function tables on internal products -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundUncurryEntry (F p z : M) : Prop :=
  ∃ x y f, pairCode p x y ∧ graphAt F x f ∧ graphAt f y z

def groundUncurryEntryF (F p z : Fin n) : Code n :=
  exQ (exQ (exQ (pairCodeF p.castSucc.castSucc.castSucc
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓
    (graphAtF F.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
      (Fin.last (n+2)) ⊓ graphAtF (Fin.last (n+2)) (Fin.last (n+1)).castSucc
        z.castSucc.castSucc.castSucc))))

theorem realize_groundUncurryEntry (F p z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundUncurryEntryF F p z).Realize e v ↔ groundUncurryEntry (v F) (v p) (v z) := by
  simp only [groundUncurryEntryF,groundUncurryEntry,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRowEntry (U x y z : M) : Prop :=
  ∃ p, pairCode p x y ∧ graphAt U p z

def groundRowEntryF (U x y z : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) x.castSucc y.castSucc ⊓
    graphAtF U.castSucc (Fin.last n) z.castSucc)

theorem realize_groundRowEntry (U x y z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRowEntryF U x y z).Realize e v ↔ groundRowEntry (v U) (v x) (v y) (v z) := by
  simp only [groundRowEntryF,groundRowEntry,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {D X Y Z A F U x : M}

theorem functionGraph.uncurry (hF : functionGraph F X A)
    (hD : groundProduct D X Y) (hf : ∀ f, belongs f A → functionGraph f Y Z) :
    ∃ U, functionGraph U D Z ∧
      ∀ x, belongs x X → ∀ y, belongs y Y → ∀ p, pairCode p x y → ∀ z,
        (graphAt U p z ↔ ∃ f, graphAt F x f ∧ graphAt f y z) := by
  obtain ⟨U,hU,hU'⟩ := ground_definable_function D Z (groundUncurryEntryF 0 1 2)
    ![F] (groundUncurryEntry F) (fun _ _ => realize_groundUncurryEntry _ _ _ _ _) (by
      intro p hp
      obtain ⟨x,hx,y,hy,hp⟩ := (hD p).mp hp
      obtain ⟨f,hfa,hxf,hu⟩ := hF.2 x hx
      obtain ⟨z,_,hyz,hz⟩ := (hf f hfa).2 y hy
      refine ⟨z,⟨x,y,f,hp,hxf,hyz⟩,?_⟩
      rintro z' ⟨x',y',f',hp',hxf',hyz'⟩
      obtain ⟨rfl,rfl⟩ := hp'.inj hp
      obtain rfl := hu f' hxf'
      exact hz z' hyz') (by
      intro p hp z hz
      obtain ⟨x,hx,y,hy,hp⟩ := (hD p).mp hp
      obtain ⟨x',y',f,hp',hxf,hyz⟩ := hz
      obtain ⟨rfl,rfl⟩ := hp'.inj hp
      exact (hf f (hF.value hx hxf)).value hy hyz)
  refine ⟨U,hU,?_⟩
  intro x hx y hy p hp z
  rw [hU' p ((hD p).mpr ⟨x,hx,y,hy,hp⟩)]
  constructor
  · rintro ⟨x',y',f,hp',hxf,hyz⟩
    obtain ⟨rfl,rfl⟩ := hp'.inj hp
    exact ⟨f,hxf,hyz⟩
  · rintro ⟨f,hxf,hyz⟩
    exact ⟨x,y,f,hp,hxf,hyz⟩

theorem functionGraph.row (hU : functionGraph U D Z)
    (hD : groundProduct D X Y) (hx : belongs x X) :
    ∃ f, functionGraph f Y Z ∧ ∀ y, belongs y Y → ∀ z,
      (graphAt f y z ↔ groundRowEntry U x y z) := by
  refine ground_definable_function Y Z (groundRowEntryF 0 1 2 3) ![U,x]
    (groundRowEntry U x) (fun _ _ => realize_groundRowEntry _ _ _ _ _ _) ?_ ?_
  · intro y hy
    obtain ⟨p,hp⟩ := pairCode_exists x y
    obtain ⟨z,_,hpz,hu⟩ := hU.2 p ((hD p).mpr ⟨x,hx,y,hy,hp⟩)
    refine ⟨z,⟨p,hp,hpz⟩,?_⟩
    rintro z' ⟨p',hp',hpz'⟩
    obtain rfl := hp'.unique hp
    exact hu z' hpz'
  · rintro y hy z ⟨p,hp,hpz⟩
    exact hU.value ((hD p).mpr ⟨x,hx,y,hy,hp⟩) hpz

end Michael.Internal
