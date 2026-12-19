module

public import Michael.First.GroundInsertionRealizeMap
public import Michael.Forcing.GroundDoubling

/-! # The output digit 2 max(x,y) + bit, in the model's arithmetic -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLarger (x y m : M) : Prop :=
  isSubset x m ∧ isSubset y m ∧ (m = x ∨ m = y)

def groundLargerF (x y m : Fin n) : Code n :=
  isSubsetF x m ⊓ (isSubsetF y m ⊓ (sameF m x ⊔ sameF m y))

theorem realize_groundLarger (x y m : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLargerF x y m).Realize a v ↔ groundLarger (v x) (v y) (v m) := by
  simp only [groundLargerF,groundLarger,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_isSubset,realize_same]

def groundBitAdd (v bit z : M) : Prop :=
  (isEmptySet bit ∧ v = z) ∨ (¬ isEmptySet bit ∧ isSuccessor v z)

def groundBitAddF (v bit z : Fin n) : Code n :=
  (isEmptySetF bit ⊓ sameF v z) ⊔ (notQ (isEmptySetF bit) ⊓ isSuccessorF v z)

theorem realize_groundBitAdd (x y m : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBitAddF x y m).Realize a v ↔ groundBitAdd (v x) (v y) (v m) := by
  simp only [groundBitAddF,groundBitAdd,notQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,BoundedFormula.realize_not,realize_isEmptySet,
    realize_same,realize_isSuccessor]

def groundEmit (L x y bit z : M) : Prop :=
  ∃ m v, groundLarger x y m ∧ graphAt L m v ∧ groundBitAdd v bit z

def groundEmitF (L x y bit z : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let m := (Fin.last n).castSucc
  let v := Fin.last (n+1)
  exQ (exQ (groundLargerF (l x) (l y) m ⊓ (graphAtF (l L) m v ⊓ groundBitAddF v (l bit) (l z))))

theorem realize_groundEmit (L x y bit z : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundEmitF L x y bit z).Realize a v ↔ groundEmit (v L) (v x) (v y) (v bit) (v z) := by
  simp only [groundEmitF,groundEmit,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    realize_groundLarger,realize_graphAt,realize_groundBitAdd,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w L x y m v bit z b z' i : M}

theorem groundDoubling.extensive (hw : omegaSet w) (hd : groundDoubling w L)
    (hi : belongs i w) (hz : graphAt L i z) : isSubset i z := by
  let φ : Code 2 := allQ (impQ (graphAtF 0 1 2) (isSubsetF 1 2))
  have h := ground_omega_induction hw φ ![L]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_graphAt,realize_isSubset] at h
  apply h _ _ i hi z hz
  · intro j he x _ t ht
    exact (he t ht).elim
  · intro j hj ih k hk x hx
    obtain ⟨u,hu,hju,_⟩ := hd.1.2 j hj
    obtain ⟨k',hk',hs⟩ := hw.1.2 j hj
    obtain rfl := hs.unique hk
    obtain ⟨r,hur,hrx⟩ := hd.successor hw hk' hs hju hx
    have hju' := ih u hju
    have hjr : belongs j r := by
      rcases ((hw.member_ordinal hj).subset_iff_le (hw.member_ordinal hu)).mp hju' with h | h
      · exact (hur j).mpr (.inl h)
      · exact (hur j).mpr (.inr h)
    intro t ht
    rcases (hs t).mp ht with ht | rfl
    · exact (hrx t).mpr (.inl ((hur t).mpr (.inl (hju' _ ht))))
    · exact (hrx _).mpr (.inl hjr)

omit [M ⊨ ZFC.theory] in
theorem groundLarger.typed (h : groundLarger x y m)
    (hx : belongs x w) (hy : belongs y w) : belongs m w := by
  rcases h.2.2 with rfl | rfl
  · exact hx
  · exact hy

theorem groundLarger.unique (h : groundLarger x y m) (h' : groundLarger x y v) : m = v := by
  apply extensionality
  intro t
  exact ⟨fun ht => h.2.2.elim (fun e => h'.1 t (e ▸ ht)) (fun e => h'.2.1 t (e ▸ ht)),
    fun ht => h'.2.2.elim (fun e => h.1 t (e ▸ ht)) (fun e => h.2.1 t (e ▸ ht))⟩

theorem groundEmit.unique (h : groundEmit L x y bit z) (hL : groundDoubling w L)
    (h' : groundEmit L x y bit z') : z = z' := by
  obtain ⟨m,v,hm,hv,he⟩ := h
  obtain ⟨m',v',hm',hv',he'⟩ := h'
  obtain rfl := hm.unique hm'
  obtain rfl := (show functionOn L w from ⟨_,hL.1⟩).single hv hv'
  rcases he with ⟨h,rfl⟩ | ⟨h,hs⟩ <;> rcases he' with ⟨h',rfl⟩ | ⟨h',hs'⟩
  · rfl
  · exact (h' h).elim
  · exact (h h').elim
  · exact hs.unique hs'

theorem ground_emit (hw : omegaSet w) (hL : groundDoubling w L)
    (hx : belongs x w) (hy : belongs y w) (bit : M) :
    ∃ z, belongs z w ∧ groundEmit L x y bit z := by
  have hm : ∃ m, groundLarger x y m := by
    rcases ground_ordinal_compare (hw.member_ordinal hx) (hw.member_ordinal hy) with h | rfl | h
    · exact ⟨y,(hw.member_ordinal hy).1 _ h,fun _ a => a,.inr rfl⟩
    · exact ⟨x,fun _ a => a,fun _ a => a,.inl rfl⟩
    · exact ⟨x,fun _ a => a,(hw.member_ordinal hx).1 _ h,.inl rfl⟩
  obtain ⟨m,hm⟩ := hm
  obtain ⟨v,hv,hv',_⟩ := hL.1.2 m (hm.typed hx hy)
  by_cases h : isEmptySet bit
  · exact ⟨v,hv,m,v,hm,hv',.inl ⟨h,rfl⟩⟩
  · obtain ⟨z,hz,hs⟩ := hw.1.2 v hv
    exact ⟨z,hz,m,v,hm,hv',.inr ⟨h,hs⟩⟩

theorem groundEmit.lower (h : groundEmit L x y bit z) (hw : omegaSet w)
    (hL : groundDoubling w L) (hx : belongs x w) (hy : belongs y w) :
    isSubset x z ∧ isSubset y z := by
  obtain ⟨m,v,hm,hv,he⟩ := h
  have hm' := hL.extensive hw (hm.typed hx hy) hv
  have hvz : isSubset v z := by
    rcases he with ⟨_,rfl⟩ | ⟨_,hs⟩
    · exact fun _ ha => ha
    · exact fun a ha => (hs a).mpr (.inl ha)
  exact ⟨fun t ht => hvz t (hm' t (hm.1 t ht)),fun t ht => hvz t (hm' t (hm.2.1 t ht))⟩

theorem groundEmit.parity {x' y' : M} (h : groundEmit L x y bit z)
    (h' : groundEmit L x' y' b z) (hw : omegaSet w) (hL : groundDoubling w L) :
    isEmptySet bit ↔ isEmptySet b := by
  obtain ⟨m,v,_,hv,he⟩ := h
  obtain ⟨m',v',_,hv',he'⟩ := h'
  have hfun : functionOn L w := ⟨_,hL.1⟩
  rcases he with ⟨h,rfl⟩ | ⟨h,hs⟩ <;> rcases he' with ⟨h',he'⟩ | ⟨h',hs'⟩
  · exact ⟨fun _ => h', fun _ => h⟩
  · exact (hL.even_ne_odd hw (hfun.domain hv) (hfun.domain hv') hv hv' hs' rfl).elim
  · exact (hL.even_ne_odd hw (hfun.domain hv') (hfun.domain hv) hv' hv hs he').elim
  · exact ⟨fun e => (h e).elim,fun e => (h' e).elim⟩

end Michael.Internal
