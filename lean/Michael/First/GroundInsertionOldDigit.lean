module

public import Michael.First.GroundInsertionOldRun

/-! # Internal coordinatewise bounds on the fusion pieces

If the descendants of a state do not admit a common bound at an
admitted coordinate k, the state must have depth < k and must have
an unbounded child with index ≤ k. Internal induction propagates
unboundedness all the way to depth k, a contradiction. No external
induction on the model's naturals is used. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}


def groundAddressDigit (F x k m : M) : Prop :=
  ∀ U, groundLabelPieces F x U → ∀ z a, belongs z U → graphAt z k a → isSubset a m

def groundAddressDigitF (F x k m : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let U := Fin.last n
  let z := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  allQ (impQ (groundLabelPiecesF F.castSucc x.castSucc U)
    (allQ (allQ (impQ (belongsF z U.castSucc.castSucc)
      (impQ (graphAtF z (l k) a) (isSubsetF a (l m)))))))

theorem realize_groundAddressDigit (F x k m : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressDigitF F x k m).Realize env v ↔ groundAddressDigit (v F) (v x) (v k) (v m) := by
  simp only [groundAddressDigitF,groundAddressDigit,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundLabelPieces,realize_belongs,
    realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundAddressBadDepth (w S F k i : M) : Prop :=
  ∃ x P v, belongs x S ∧ groundLabelTag x P v i ∧
    ¬ ∃ m, belongs m w ∧ groundAddressDigit F x k m

def groundAddressBadDepthF (w S F k i : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc
  let P := (Fin.last (n+1)).castSucc
  let v := Fin.last (n+2)
  let m := Fin.last (n+3)
  exQ (exQ (exQ (belongsF x (l S) ⊓ (groundLabelTagF x P v (l i) ⊓
    notQ (exQ (belongsF m (l w).castSucc ⊓
      groundAddressDigitF (l F).castSucc x.castSucc (l k).castSucc m))))))

theorem realize_groundAddressBadDepth (w S F k i : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressBadDepthF w S F k i).Realize env v ↔
    groundAddressBadDepth (v w) (v S) (v F) (v k) (v i) := by
  simp only [groundAddressBadDepthF,groundAddressBadDepth,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_belongs,realize_groundLabelTag,
    realize_groundAddressDigit,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]
variable {w A I d X D R S J L F E x P v i j k s t y f C Q b m : M}

/-- A single coordinate at the terminal family and all sufficiently
precise children is bounded by the terminal majorant. -/
theorem groundLabelRun.address_cover (h : groundLabelRun w A d X D D E S J L F)
    (hb : groundAddressRows w I d F) (hx : belongs x S) (ht : groundLabelTag x P v i)
    (hsk : graphAt d s k) (hs : groundAddressPasses I s) (hc : atomLookup F x C f) :
    ∃ m, belongs m w ∧ ∀ U, groundLabelPieces F x U → ∀ z a, belongs z U → graphAt z k a →
      isSubset a m ∨ (belongs i k ∧ ∃ j y V, (belongs j k ∨ j = k) ∧ graphAt f j y ∧
        groundLabelPieces F y V ∧ belongs z V) := by
  have hw := h.space.1
  have hk := h.space.index.1.value (h.space.indexDomain.domain hsk) hsk
  obtain ⟨_,hf,G,l,_,hil,hn⟩ := h.info ht hc
  obtain ⟨b,hb',hbx⟩ := hc
  obtain ⟨_,_,r,hb'',hr,hc',hnear⟩ := hb _ _ hbx
  obtain ⟨rfl,rfl⟩ := hb'.inj hb''
  obtain ⟨m,hm,hrm,_⟩ := hr.2 k hk
  refine ⟨m,hm,?_⟩
  intro U hu z a hz ha
  obtain ⟨u,T,g,hxu,hT,hz'⟩ := (hu _).mp hz
  rcases h.split hx hxu with rfl | ⟨j,y,⟨C',f',hc'',hy⟩,hyu⟩
  · obtain ⟨rfl,rfl⟩ := h.rows.atom_single ⟨b,hb',hbx⟩ hT
    exact .inl (hc' z hz' s k hsk hs a m ha hrm)
  obtain ⟨rfl,rfl⟩ := h.rows.atom_single ⟨b,hb',hbx⟩ hc''
  obtain ⟨_,t,Q,_,hy',hq⟩ := hn _ _ hy
  have hj := functionOn.domain (f := f) (A := w) ⟨S,hf⟩ hy
  have hys := hf.value hj hy
  have hzQ := h.terminal hys hy' hyu hT _ hz'
  have bounded (p : M) (hkp : belongs k p) (hne : groundLabelNear C p Q) : isSubset a m := by
    obtain ⟨t,ht',heq⟩ := hne z hzQ
    exact hc' _ ht' s k hsk hs a m ((heq k hkp a).mpr ha) hrm
  rcases ground_ordinal_compare (hw.member_ordinal (h.states.info hx ht).2.2.2)
    (hw.member_ordinal hk) with hik | he | hki
  · rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hk) with hjk | hjk | hkj
    · obtain ⟨V,hV⟩ := h.pieces hys
      exact .inr ⟨hik,j,y,V,.inl hjk,hy,hV,hV.terminal hyu hT _ hz'⟩
    · obtain ⟨V,hV⟩ := h.pieces hys
      exact .inr ⟨hik,j,y,V,.inr hjk,hy,hV,hV.terminal hyu hT _ hz'⟩
    · exact .inl (bounded j hkj hq.2.2.2.2.1)
  · obtain ⟨_,_,_,hy'',hne⟩ := hnear j y hy
    obtain ⟨rfl,rfl,rfl⟩ := hy'.inj hy''
    exact .inl (bounded l ((hil k).mpr (.inr he.symm)) hne)
  · obtain ⟨_,_,_,hy'',hne⟩ := hnear j y hy
    obtain ⟨rfl,rfl,rfl⟩ := hy'.inj hy''
    exact .inl (bounded l ((hil k).mpr (.inl hki)) hne)

theorem groundLabelRun.bad_step (h : groundLabelRun w A d X D D E S J L F)
    (hb : groundAddressRows w I d F) (hsk : graphAt d s k) (hs : groundAddressPasses I s)
    (hbad : groundAddressBadDepth w S F k i) :
    belongs i k ∧ ∀ j, isSuccessor i j → groundAddressBadDepth w S F k j := by
  obtain ⟨x,P,v,hx,ht,hbad⟩ := hbad
  obtain ⟨C,f,hc⟩ := h.row hx
  obtain ⟨m,hm,hcov⟩ := h.address_cover hb hx ht hsk hs hc
  have hw := h.space.1
  have hk := h.space.index.1.value (h.space.indexDomain.domain hsk) hsk
  obtain ⟨l,hl,hkl⟩ := hw.1.2 k hk
  have hf := h.children hc
  constructor
  · by_contra hn
    exact hbad ⟨m,hm,fun U hu z a hz ha => (hcov U hu z a hz ha).resolve_right
      (fun h => hn h.1)⟩
  intro j hij
  by_contra hn
  let φ : Code 6 := belongsF 5 0 ⊓ allQ (impQ (graphAtF 1 4 6) (groundAddressDigitF 2 6 3 5))
  obtain ⟨g,hg,he⟩ := ground_uniformize l φ ![w,f,F,k] (by
    intro p hp
    obtain ⟨y,hy,hpy,hu⟩ := hf.2 p (hw.transitive _ hl p hp)
    obtain ⟨T,t,l',_,hy',hil,_⟩ := h.edge ht ⟨C,f,hc,hpy⟩
    obtain rfl := hij.unique hil
    have hg : ∃ c, belongs c w ∧ groundAddressDigit F y k c := by
      by_contra hb'
      exact hn ⟨y,T,t,hy,hy',hb'⟩
    obtain ⟨c,hc',hcy⟩ := hg
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_groundAddressDigit]
    refine ⟨c,hc',?_⟩
    change ∀ u, graphAt f p u → groundAddressDigit F u k c
    intro u hup
    obtain rfl := hu u hup
    exact hcy)
  simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_groundAddressDigit] at he
  change ∀ p c, graphAt g p c → belongs c w ∧ ∀ y, graphAt f p y → groundAddressDigit F y k c at he
  obtain ⟨q,hq,hq'⟩ := hw.finite_values_bounded hl (hg.bounded_by (fun p c hg => (he p c hg).1))
  obtain ⟨b,hb',hqb,hmb⟩ := hw.bound_step hq hm
  refine hbad ⟨b,hb',?_⟩
  intro U hu z a hz ha
  rcases hcov U hu z a hz ha with ham | ⟨_,p,y,V,hp,hpy,hV,hz'⟩
  · exact fun u hu => (hw.member_ordinal hb').1 m hmb u (ham u hu)
  have hpl := (hkl p).mpr hp
  obtain ⟨c,hgc,_⟩ := hg.entry hpl
  have hcb := hqb _ (hq' p c hpl hgc)
  exact fun u hu => (hw.member_ordinal hb').1 c hcb u
    ((he p c hgc).2 _ hpy V hV z a hz' ha u hu)

theorem groundLabelRun.root_digit (h : groundLabelRun w A d X D D E S J L F)
    (hb : groundAddressRows w I d F) (hx : belongs x S) (ht : groundLabelTag x P v i)
    (hi : isEmptySet i) (hsk : graphAt d s k) (hs : groundAddressPasses I s) :
    ∃ m, belongs m w ∧ groundAddressDigit F x k m := by
  by_contra hn
  have hk := h.space.index.1.value (h.space.indexDomain.domain hsk) hsk
  have hInd := ground_omega_induction h.space.1 (groundAddressBadDepthF 0 1 2 3 4) ![w,S,F,k]
  simp only [realize_groundAddressBadDepth] at hInd
  have hbad : groundAddressBadDepth w S F k k := by
    apply hInd _ _ k hk
    · intro j hj
      obtain rfl := hi.unique hj
      exact ⟨x,P,v,hx,ht,hn⟩
    · intro j _ hj
      exact (h.bad_step hb hsk hs hj).2
  exact ground_not_self k (h.bad_step hb hsk hs hbad).1

end Michael.Internal
