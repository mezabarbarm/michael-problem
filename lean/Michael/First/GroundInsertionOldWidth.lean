module

public import Michael.First.GroundInsertionOldFusion
public import Michael.Forcing.GroundPairing

/-! # A ground width with space for diagonalization

Use the existing internal pairing E(t,j) = (2t+1) · 2^j.
At i = E(t,t+1) set f(i) = t+1, and otherwise set f(i) = i+1.
At this special level each index j ≤ t has its own coordinate E(t,j)
strictly between t and i. The exceptional levels with width below any
given threshold form a finite set in the model, so f tends to infinity.
No cardinal arithmetic on externally nonstandard levels is needed. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}


def groundAddressPairOrder (E t i : M) : Prop :=
  ∀ y, groundPairValue E t i y → belongs t y ∧
    ∀ j z, belongs j i → groundPairValue E t j z → belongs z y

def groundAddressPairOrderF (E t i : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let y := Fin.last n
  let j := (Fin.last (n+1)).castSucc
  let z := Fin.last (n+2)
  allQ (impQ (groundPairValueF E.castSucc t.castSucc i.castSucc y)
    (belongsF t.castSucc y ⊓ allQ (allQ (impQ (belongsF j (l i))
      (impQ (groundPairValueF (l E) (l t) j z) (belongsF z y.castSucc.castSucc))))))

theorem realize_groundAddressPairOrder (E t i : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressPairOrderF E t i).Realize env v ↔ groundAddressPairOrder (v E) (v t) (v i) := by
  simp only [groundAddressPairOrderF,groundAddressPairOrder,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_groundPairValue,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]
variable {w A I d X D R S J L F E x P v i j k s t y f C Q b m : M}

theorem groundPairFamily.address_order (hw : omegaSet w) (hd : groundDoubling w d)
    (hE : groundPairFamily w d E) (ht : belongs t w) (hi : belongs i w) :
    groundAddressPairOrder E t i := by
  have hind := ground_omega_induction hw (groundAddressPairOrderF 0 1 2) ![E,t]
  simp only [realize_groundAddressPairOrder] at hind
  apply hind _ _ i hi
  · intro j hj y hy
    obtain ⟨z,hz,hzy⟩ := hE.value_zero hy hj
    have htz := hd.extensive hw ht hz
    exact ⟨(hzy _).mpr (((hw.member_ordinal ht).subset_iff_le
      (hw.member_ordinal (hd.1.value ht hz))).mp htz),fun k _ hk => (hj k hk).elim⟩
  intro j hj ih k hjk y hy
  obtain ⟨k',hk',hjk'⟩ := hw.1.2 _ hj
  have hk : belongs k w := hjk'.unique hjk ▸ hk'
  obtain ⟨u,hu,huy⟩ := hE.value_successor hw hk hjk hy
  have huw := hE.value_mem hu
  have hyw := hE.value_mem hy
  have hlt : belongs u y := by
    rcases ((hw.member_ordinal huw).subset_iff_le (hw.member_ordinal hyw)).mp
        (hd.extensive hw huw huy) with h | he
    · exact h
    · have hjk' := (hE.injective hw hd ht ht hj hk hu (he.symm ▸ hy)).2
      exact (ground_not_self j (hjk'.symm ▸ (hjk j).mpr (.inr rfl))).elim
  refine ⟨(hw.member_ordinal hyw).1 _ hlt _ (ih _ hu).1,?_⟩
  intro a z ha hz
  rcases (hjk a).mp ha with haj | rfl
  · exact (hw.member_ordinal hyw).1 _ hlt _ ((ih u hu).2 a z haj hz)
  · obtain ⟨v,_,hun⟩ := hE.value_existsUnique ht hj
    have hzu := (hun _ hz).trans (hun _ hu).symm
    exact hzu.symm ▸ hlt

theorem groundPairFamily.address_width (hw : omegaSet w) (hd : groundDoubling w d)
    (hE : groundPairFamily w d E) :
    ∃ f, groundWidth w f ∧ ∀ t p i, belongs t w → isSuccessor t p →
      groundPairValue E t p i → graphAt f i p := by
  let φ : Code 3 := exQ (isSuccessorF 1 3 ⊓ groundPairValueF 0 1 3 2)
  let rel := fun t i => ∃ p, isSuccessor t p ∧ groundPairValue E t p i
  have eq (t i : M) : φ.Realize default (Fin.snoc (Fin.snoc ![E] t) i) ↔ rel t i := by
    simp only [φ,rel,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_isSuccessor,realize_groundPairValue]
    rfl
  obtain ⟨L,hL,hL'⟩ := ground_definable_function w w φ ![E] rel eq (by
    intro t ht
    obtain ⟨p,hp,hs⟩ := hw.1.2 _ ht
    obtain ⟨i,hi,hu⟩ := hE.value_existsUnique ht hp
    refine ⟨i,⟨p,hs,hi⟩,?_⟩
    rintro j ⟨p',hs',hj⟩
    obtain rfl := hs.unique hs'
    exact hu _ hj) (by
      rintro _ _ _ ⟨_,_,hi⟩
      exact hE.value_mem hi)
  let ψ : Code 3 := exQ (graphAtF 0 3 1 ⊓ isSuccessorF 3 2) ⊔
    (notQ (exQ (graphAtF 0 3 1)) ⊓ isSuccessorF 1 2)
  obtain ⟨f,hf,h⟩ := ground_uniformize w ψ ![L] (by
    intro i hi
    simp only [ψ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_isSuccessor]
    change ∃ p, (∃ t, graphAt L t i ∧ isSuccessor t p) ∨
      (¬ (∃ t, graphAt L t i)) ∧ isSuccessor i p
    by_cases hx : ∃ t, graphAt L t i
    · obtain ⟨t,ht⟩ := hx
      obtain ⟨p,hp⟩ := ground_successor t
      exact ⟨p,.inl ⟨t,ht,hp⟩⟩
    · obtain ⟨p,hp⟩ := ground_successor i
      exact ⟨p,.inr ⟨hx,hp⟩⟩)
  simp only [ψ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_isSuccessor] at h
  change ∀ i p, graphAt f i p → (∃ t, graphAt L t i ∧ isSuccessor t p) ∨
    (¬ (∃ t, graphAt L t i)) ∧ isSuccessor i p at h
  have hLw : functionOn L w := ⟨w,hL⟩
  have hs (i p : M) (hp : graphAt f i p) :
      ∃ t, belongs t w ∧ isSuccessor t p ∧ (graphAt L t i ∨ t = i) := by
    rcases h i p hp with ⟨t,ht,hp'⟩ | ⟨_,hp'⟩
    · exact ⟨t,hLw.domain ht,hp',.inl ht⟩
    · exact ⟨i,hf.domain hp,hp',.inr rfl⟩
  refine ⟨f,⟨hf.bounded_by ?_,?_,?_⟩,?_⟩
  · intro i p hp
    obtain ⟨t,ht,htp,_⟩ := hs i p hp
    obtain ⟨p',hp',htp'⟩ := hw.1.2 _ ht
    exact htp'.unique htp ▸ hp'
  · intro i p hp he
    obtain ⟨t,_,htp,_⟩ := hs i p hp
    exact he t ((htp t).mpr (.inr rfl))
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := (groundFinite.omega_member ha).values_bounded_on hw hL (hw.transitive _ ha)
    obtain ⟨N,hN,hqN,haN⟩ := hw.bound_step hq ha
    refine ⟨N,hN,?_⟩
    intro i p hp hn
    obtain ⟨t,ht,htp,he⟩ := hs i p hp
    have hta : ¬belongs t a := by
      intro hta
      rcases he with hti | rfl
      · exact hn (hqN i (hq' t i hta hti))
      · exact hn ((hw.member_ordinal hN).1 a haN t hta)
    intro x hx
    apply (htp x).mpr
    rcases ground_ordinal_compare (hw.member_ordinal ha) (hw.member_ordinal ht) with h | rfl | h
    · exact .inl ((hw.member_ordinal ht).1 _ h x hx)
    · exact .inl hx
    · exact (hta h).elim
  · intro t p i ht htp hi
    have hti := (hL' t ht i).mpr ⟨p,htp,hi⟩
    obtain ⟨u,hu,_⟩ := hf.entry (hE.value_mem hi)
    rcases h i u hu with ⟨a,ha,hau⟩ | ⟨hn,_⟩
    · have haw := hLw.domain ha
      obtain ⟨q,hq,hqi⟩ := (hL' a haw i).mp ha
      obtain ⟨p',hp',htp'⟩ := hw.1.2 t ht
      obtain ⟨q',hq',haq'⟩ := hw.1.2 a haw
      obtain rfl := htp.unique htp'
      obtain rfl := hq.unique haq'
      obtain ⟨rfl,rfl⟩ := hE.injective hw hd ht haw hp' hq' hi hqi
      exact hau.unique htp ▸ hu
    · exact (hn ⟨t,hti⟩).elim

end Michael.Internal
