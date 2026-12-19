module

public import Michael.First.GroundInsertionOldCenter
public import Michael.First.GroundLabelMaster

/-! # Internal fusion with precision in both width and depth

For a child j of a state at depth i use precision at least j and
at least i+1. This replaces coding paths by ranks. At coordinate k,
only children with j ≤ k of nodes of depth < k can require extra
bounds. The run itself remains the usual run, with no additional
dense set to meet. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}


def groundAddressNear (C y : M) : Prop :=
  ∃ Q v i, groundLabelTag y Q v i ∧ groundLabelNear C i Q

def groundAddressNearF (C y : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let Q := (Fin.last n).castSucc.castSucc
  let v := (Fin.last (n+1)).castSucc
  let i := Fin.last (n+2)
  exQ (exQ (exQ (groundLabelTagF (l y) Q v i ⊓ groundLabelNearF (l C) i Q)))

theorem realize_groundAddressNear (C y : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressNearF C y).Realize env v ↔ groundAddressNear (v C) (v y) := by
  simp only [groundAddressNearF,groundAddressNear,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundLabelTag,realize_groundLabelNear,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundAddressRow (w I d b : M) : Prop :=
  ∃ C f r, pairCode b C f ∧ functionGraph r w w ∧
    (∀ z, belongs z C → groundAddressBound I d r z) ∧
    ∀ j y, graphAt f j y → groundAddressNear C y

def groundAddressRowF (w I d b : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let C := (Fin.last n).castSucc.castSucc
  let f := (Fin.last (n+1)).castSucc
  let r := Fin.last (n+2)
  let z := Fin.last (n+3)
  let y := Fin.last (n+4)
  exQ (exQ (exQ (pairCodeF (l b) C f ⊓ (functionGraphF r (l w) (l w) ⊓
    (allQ (impQ (belongsF z C.castSucc) (groundAddressBoundF
      (l I).castSucc (l d).castSucc r.castSucc z)) ⊓
    allQ (allQ (impQ (graphAtF f.castSucc.castSucc z.castSucc y)
      (groundAddressNearF C.castSucc.castSucc y))))))))

theorem realize_groundAddressRow (w I d b : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressRowF w I d b).Realize env v ↔ groundAddressRow (v w) (v I) (v d) (v b) := by
  simp only [groundAddressRowF,groundAddressRow,exQ,allQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_pairCode,realize_functionGraph,realize_belongs,realize_groundAddressBound,
    realize_graphAt,realize_groundAddressNear,Fin.snoc_last,Fin.snoc_castSucc]

def groundAddressRows (w I d F : M) : Prop :=
  ∀ x b, graphAt F x b → groundAddressRow w I d b

variable [M ⊨ ZFC.theory]
variable {w A I d X D R S J L F E x P v i j k s t y f C Q b m : M}

theorem groundLabelOrder.address_row (H : groundLabelOrder w A d X D R)
    (hI : groundAddressOmission A I) (hs : groundLabelStates w A D D S)
    (hj : groundLabelSchedule w A J) (hL : ∀ i, belongs i w → graphAt L i D)
    (hx : belongs x S) :
    ∃ b, groundLabelRow w A d X D D S J L x b ∧ groundAddressRow w I d b := by
  obtain ⟨P,v,i,ht,hp,_,hv,hi⟩ := (hs _).mp hx
  obtain ⟨k,hk,hik⟩ := H.1.1.1.2 i hi
  obtain ⟨C,r,hC,hr,hb⟩ := ((H.2.1 _).mp hp).center_bounded H.1 hv.1 hv.2 hI
  let φ : Code 7 := groundLabelNextF 0 1 1 1 2 3 4 5 6 ⊓ groundAddressNearF 3 6
  obtain ⟨f,hf,he⟩ := ground_uniformize w φ ![J,D,P,C,k] (by
    intro j hjw
    simp only [φ,BoundedFormula.realize_inf,realize_groundLabelNext,realize_groundAddressNear]
    obtain ⟨s,t,hj',hs',_⟩ := hj.2.1 j hjw
    obtain ⟨m,hm,hjm,hkm⟩ := H.1.1.bound_step hjw hk
    obtain ⟨Q,hQ,hnear,hwithin⟩ := hC.approach H hp hv hs' hm
    obtain ⟨y,hy⟩ := ground_label_tag Q t k
    obtain ⟨hq,_,hle⟩ := (H.2.2.at_iff Q P).mp hQ
    have aux (l : M) (hl : isSubset l m) : groundLabelNear C l Q := by
      intro z hz
      obtain ⟨u,hu,he⟩ := hnear z hz
      exact ⟨u,hu,fun a ha => he _ (hl a ha)⟩
    exact ⟨y,⟨s,t,Q,hj',hy,hq,hq,hq,hle,aux _ hjm,hwithin⟩,
      Q,t,k,hy,aux _ ((H.1.1.member_ordinal hm).1 _ hkm)⟩)
  simp only [φ,BoundedFormula.realize_inf,realize_groundLabelNext,realize_groundAddressNear] at he
  change ∀ j y, graphAt f j y → groundLabelNext J D D D P C k j y ∧ groundAddressNear C y at he
  obtain ⟨b,hb'⟩ := pairCode_exists C f
  refine ⟨b,⟨P,v,i,ht,D,k,hL i hi,hik,C,f,hb',hC,hf.bounded_by ?_,
    fun j y hy => (he j y hy).1⟩,C,f,r,hb',hr,hb,fun j y hy => (he j y hy).2⟩
  intro j y hy
  obtain ⟨s,t,Q,hst,hy',hq⟩ := (he j y hy).1
  obtain ⟨_,_,hj',_,ht'⟩ := hj.2.1 j (hf.domain hy)
  obtain ⟨rfl,rfl⟩ := hj.1.atom_single hst hj'
  exact (hs y).mpr ⟨Q,t,k,hy',hq.1,hq.2.1,ht',hk⟩

theorem groundLabelOrder.address_run (H : groundLabelOrder w A d X D R)
    (hI : groundAddressOmission A I) :
    ∃ E S J L F, groundLabelRun w A d X D D E S J L F ∧ groundAddressRows w I d F := by
  obtain ⟨S,hs⟩ := ground_label_states H.1.1 A D D
  obtain ⟨J,hj⟩ := ground_label_schedule H.1
  obtain ⟨E,hE⟩ := doubleton_exists D D
  obtain ⟨L,hL,hL'⟩ := ground_definable_function w E (sameF 2 0) ![D] (fun _ x => x = D)
    (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨D,rfl,fun _ h => h⟩)
    (fun _ _ x hx => (hE x).mpr (.inl hx))
  have hconst : ∀ i, belongs i w → graphAt L i D := fun i hi => (hL' i hi D).mpr rfl
  have hsurj : surjectiveGraph L w E := by
    refine ⟨hL,?_⟩
    intro u hu
    have heq : u = D := ((hE u).mp hu).elim id id
    subst u
    obtain ⟨e,he,_⟩ := H.1.1.1.1
    exact ⟨e,he,hconst _ he⟩
  let ψ : Code 11 := groundLabelRowF 0 1 2 3 4 4 5 6 7 9 10 ⊓ groundAddressRowF 0 8 2 10
  obtain ⟨F,hF,hf⟩ := ground_uniformize S ψ ![w,A,d,X,D,S,J,L,I] (by
    intro x hx
    simp only [ψ,BoundedFormula.realize_inf,realize_groundLabelRow,realize_groundAddressRow]
    exact H.address_row hI hs hj hconst hx)
  simp only [ψ,BoundedFormula.realize_inf,realize_groundLabelRow,realize_groundAddressRow] at hf
  exact ⟨E,S,J,L,F,⟨H.1,H.2.1,hs,hj,hsurj,hF,fun x b h => (hf x b h).1⟩,
    fun x b h => (hf x b h).2⟩

end Michael.Internal
