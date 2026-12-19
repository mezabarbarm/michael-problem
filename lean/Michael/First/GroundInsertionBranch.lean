module

public import Michael.First.GroundLabelLimitPair
public import Michael.Model.GroundDelay

/-!
# The branch choice in the insertion argument, over arbitrary models

For an internally closed section whose first projection is unbounded,
choose one delay and one starting coordinate *before* seeing the target.
A nondecreasing target with gaps of this delay is bounded from that
coordinate on by the maximum of the parameter and the running maximum
of a single point in the projection.

The running maximum is intentional: the projected function need not be
monotone. This is exactly what the prefix bound in groundLabelDemand uses.
Nothing here assumes that the internal natural numbers are standard.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

/-- A table of splitting coordinates for the active blocks. -/
def groundInsertionSplits (w X U E : M) : Prop :=
  functionGraph E U w ∧ ∀ b k, graphAt E b k →
    (∀ m, groundLabelBlock w b m → isSubset m k) ∧
    ∀ j, belongs j w → ∃ c, belongs c U ∧ groundLabelJump w X b c k j

/-- The step recorded for a gap starting at n. -/
def groundInsertionStep (w X U E a b n l : M) : Prop :=
  ∃ k t c, graphAt E b k ∧ graphAt a n t ∧ belongs c U ∧
    groundLabelJump w X b c k t ∧ graphAt E c l

/-- An edge that will be used after the target z has been chosen. -/
def groundInsertionEdge (w X E a z b c : M) : Prop :=
  ∃ k l n t, graphAt E b k ∧ graphAt E c l ∧ graphAt a n t ∧
    groundLabelJump w X b c k t ∧ groundLabelBelow z n a n ∧
    ∀ i, isSubset n i → belongs i l → groundLabelBelow z i a i

/-- The running maximum formulation of the required lower bound. -/
def groundInsertionBound (w a z x N : M) : Prop :=
  ∀ i, belongs i w → isSubset N i →
    groundLabelBelow z i a i ∨ ∃ k, belongs k w ∧ isSubset k i ∧ groundLabelBelow z i x k

variable [M ⊨ ZFC.theory] {w X U E a b c R p T z q F N x y d r : M}

theorem groundLabelCertificate.insertion_splits (hT : groundLabelBlocks w T)
    (h : groundLabelCertificate w X R p T U) :
    ∃ E, groundInsertionSplits w X U E := by
  let φ : Code 5 := belongsF 4 0 ⊓
    (allQ (impQ (groundLabelBlockF 0 3 5) (isSubsetF 5 4)) ⊓
     allQ (impQ (belongsF 5 0) (exQ (belongsF 6 2 ⊓ groundLabelJumpF 0 1 3 6 4 5))))
  have eqv (b k : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,X,U] b) k) ↔
      belongs k w ∧ (∀ m, groundLabelBlock w b m → isSubset m k) ∧
      ∀ j, belongs j w → ∃ c, belongs c U ∧ groundLabelJump w X b c k j := by
    simp only [φ, allQ, exQ, impQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs,
      realize_groundLabelBlock, realize_isSubset, realize_groundLabelJump]
    rfl
  obtain ⟨E,hE,he⟩ := ground_uniformize U φ ![w,X,U] (by
    intro b hb
    obtain ⟨m,_,hm⟩ := (hT _).mp (h.1 _ hb)
    obtain ⟨k,hk,hmk,hj⟩ := (h.2.2 b hb).2 m hm
    exact ⟨k,(eqv b k).mpr ⟨hk,fun _ hm' => hm.unique hm' ▸ hmk,hj⟩⟩)
  simp only [eqv] at he
  exact ⟨E,hE.bounded_by (fun _ _ e => (he _ _ e).1),fun _ _ e => (he _ _ e).2⟩

set_option maxHeartbeats 800000 in
theorem groundInsertionSplits.rows (h : groundInsertionSplits w X U E)
    (hX : groundFunctions X w w) (ha : functionGraph a w w) :
    ∃ F, functionGraph F U X ∧ ∀ b f, graphAt F b f →
      ∀ n, belongs n w → ∃ l, graphAt f n l ∧ groundInsertionStep w X U E a b n l := by
  let ψ : Code 8 := exQ (exQ (exQ (graphAtF 3 5 8 ⊓ (graphAtF 4 6 9 ⊓
    (belongsF 10 2 ⊓ (groundLabelJumpF 0 1 5 10 8 9 ⊓ graphAtF 3 10 7))))))
  have valid (b n l : M) : ψ.Realize default
      (Fin.snoc (Fin.snoc ![w,X,U,E,a,b] n) l) ↔ groundInsertionStep w X U E a b n l := by
    simp only [ψ, groundInsertionStep, exQ, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_graphAt, realize_belongs, realize_groundLabelJump]
    rfl
  let φ : Code 7 := belongsF 6 1 ⊓ allQ (impQ (belongsF 7 0) (exQ
    (graphAtF 6 7 8 ⊓ exQ (exQ (exQ (graphAtF 3 5 9 ⊓ (graphAtF 4 7 10 ⊓
      (belongsF 11 2 ⊓ (groundLabelJumpF 0 1 5 11 9 10 ⊓ graphAtF 3 11 8)))))))))
  have eqv (b f : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,X,U,E,a] b) f) ↔
      belongs f X ∧ ∀ n, belongs n w → ∃ l, graphAt f n l ∧
        groundInsertionStep w X U E a b n l := by
    simp only [φ, groundInsertionStep, allQ, impQ, exQ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_graphAt, realize_belongs, realize_groundLabelJump]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize U φ ![w,X,U,E,a] (by
    intro b hb
    obtain ⟨k,_,hk,_⟩ := h.1.2 _ hb
    obtain ⟨f,hf,hstep⟩ := ground_uniformize w ψ ![w,X,U,E,a,b] (by
      intro n hn
      obtain ⟨t,ht,ht',_⟩ := ha.2 _ hn
      obtain ⟨c,hc,hc'⟩ := (h.2 _ _ hk).2 _ ht
      obtain ⟨l,_,hl,_⟩ := h.1.2 _ hc
      exact ⟨l,(valid b n l).mpr ⟨k,t,c,hk,ht',hc,hc',hl⟩⟩)
    simp only [valid] at hstep
    have hfw : functionGraph f w w := hf.bounded_by (by
      intro n l hl
      obtain ⟨_,_,_,_,_,hc,_,he⟩ := hstep _ _ hl
      exact h.1.value hc he)
    refine ⟨f,(eqv b f).mpr ⟨(hX f).mpr hfw,?_⟩⟩
    intro n hn
    obtain ⟨l,hl,_⟩ := hf.entry hn
    exact ⟨l,hl,hstep n l hl⟩)
  simp only [eqv] at hf
  exact ⟨F,hF.bounded_by (fun _ _ e => (hf _ _ e).1),fun _ _ e => (hf _ _ e).2⟩

/-- One real bounds the chosen next splitting coordinate for every active
block, eventually in the index of the gap. Only the bound, not the
eventual threshold, needs to be independent of the block. -/
theorem groundInsertionSplits.delay (hw : omegaSet w) (hX : groundFunctions X w w)
    (h : groundInsertionSplits w X U E) (hU : embeds U w) (hb : belongs b U)
    (ha : functionGraph a w w) :
    ∃ q, groundMonPlus w q ∧ ∀ z, groundGap w z a q →
      ∀ b, belongs b U → ∃ c, belongs c U ∧ groundInsertionEdge w X E a z b c := by
  obtain ⟨F,hF,hsteps⟩ := h.rows hX ha
  obtain ⟨L,hL⟩ := hU.surjection hb
  obtain ⟨g,hg,he⟩ := ground_uniformize w (groundLabelCeilingF 0 1 2 3 4 5) ![w,L,F,a]
    (by
      intro n hn
      simp only [realize_groundLabelCeiling]
      exact groundLabelCeiling.exists hw hX hL.1 hF ha hn)
  simp only [realize_groundLabelCeiling] at he
  have hgw : functionGraph g w w := hg.bounded_by fun _ _ e => (he _ _ e).1
  obtain ⟨q,hq,hgq⟩ := ground_monotone_envelope hw hgw
  refine ⟨q,hq,fun z hz b hb => ?_⟩
  obtain ⟨i,hi,hib⟩ := hL.2 b hb
  obtain ⟨s,hs,his⟩ := hw.1.2 i hi
  obtain ⟨n,j,hsn,hnj,hj,hr⟩ := hz s hs
  have hn := (show functionOn q w from ⟨w,hq.1⟩).domain hnj
  obtain ⟨f,_,hbf,_⟩ := hF.2 _ hb
  obtain ⟨l,hl,k,t,c,hk,ht,hc,hjump,hcl⟩ := hsteps b f hbf n hn
  obtain ⟨m,hm,_⟩ := hg.entry hn
  have hlj := hgq n m j hm hnj l ((he _ _ hm).2.2 i
    (hsn i ((his i).mpr (.inr rfl))) l ⟨b,f,hib,hbf,hl⟩)
  exact ⟨c,hc,k,l,n,t,hk,hcl,ht,hjump,
    fun v u => hr n v u (fun _ => id) (hq.2.2 _ _ hnj),fun i hni hil v u =>
    hr i v u hni (fun _ hx => (hw.member_ordinal hj).1 l hlj _ ((hw.member_ordinal (hw.transitive _ hj _ hlj)).1 _ hil _ hx))⟩

theorem groundInsertionEdge.grows (hw : omegaSet w) (hT : groundLabelBlocks w T)
    (h : groundInsertionSplits w X U E) (hb : belongs b T) (hc : belongs c T)
    (he : groundInsertionEdge w X E a z b c) : groundLabelGrows w b c := by
  obtain ⟨k,_,_,_,hk,_,_,hj,_⟩ := he
  refine ⟨hj.1,fun m l hm hl => ?_⟩
  obtain ⟨_,hlw,hl'⟩ := (hT c).mp hc
  obtain rfl := hl.unique hl'
  have hkl := hj.2.1 _ hl
  have hkw := hw.transitive _ hlw _ hkl
  have hmk := (h.2 _ _ hk).1 _ hm
  obtain ⟨_,hmw,hm'⟩ := (hT b).mp hb
  obtain rfl := hm.unique hm'
  exact (hw.member_ordinal hmw).subset_mem (hw.member_ordinal hkw)
    (hw.member_ordinal hlw) hmk hkl

set_option maxHeartbeats 800000 in
theorem groundInsertionSplits.chain (hw : omegaSet w) (hT : groundLabelBlocks w T)
    (h : groundInsertionSplits w X U E) (hU : isSubset U T) (hb : belongs b U)
    (hstep : ∀ b, belongs b U → ∃ c, belongs c U ∧ groundInsertionEdge w X E a z b c) :
    ∃ g, functionGraph g w U ∧ (∀ e, isEmptySet e → graphAt g e b) ∧
      (∀ i, belongs i w → groundLabelChainAt w g i) ∧
      ∀ i j v s, isSuccessor i j → graphAt g i v → graphAt g j s →
        groundInsertionEdge w X E a z v s := by
  let φ : Code 8 := belongsF 7 0 ⊓ exQ (exQ (exQ (exQ (graphAtF 3 6 8 ⊓
    (graphAtF 3 7 9 ⊓ (graphAtF 4 10 11 ⊓ (groundLabelJumpF 1 2 6 7 8 11 ⊓
    (groundLabelBelowF 5 10 4 10 ⊓
    allQ (impQ (isSubsetF 10 12) (impQ (belongsF 12 9) (groundLabelBelowF 5 12 4 12)))))))))))
  have eqv (v s : M) : φ.Realize default
      (Fin.snoc (Fin.snoc ![U,w,X,E,a,z] v) s) ↔
        belongs s U ∧ groundInsertionEdge w X E a z v s := by
    simp only [φ, groundInsertionEdge, allQ, impQ, exQ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_graphAt, realize_belongs, realize_isSubset, realize_groundLabelJump,
      realize_groundLabelBelow]
    rfl
  obtain ⟨D,hD,hd⟩ := ground_uniformize U φ ![U,w,X,E,a,z] (by
    intro v hv
    obtain ⟨s,hs⟩ := hstep v hv
    exact ⟨s,(eqv v s).mpr hs⟩)
  simp only [eqv] at hd
  obtain ⟨g,hg,hstart,hnext⟩ := ground_orbit hw hb
    (show functionGraph D U U from hD.bounded_by fun _ _ e => (hd _ _ e).1)
  have hedge (i j v s : M) (hrs : isSuccessor i j) (hv : graphAt g i v)
      (hs : graphAt g j s) : groundInsertionEdge w X E a z v s :=
    (hd _ _ (hnext i j v s hrs hv hs)).2
  refine ⟨g,hg,hstart,fun _ hi => ground_label_chain hw hT (hg.widen hU) ?_ hi,hedge⟩
  intro i j v s hrs hv hs
  have hf : functionOn g w := ⟨U,hg⟩
  exact (hedge i j v s hrs hv hs).grows hw hT h (hU _ (hg.value (hf.domain hv) hv))
    (hU _ (hg.value (hf.domain hs) hs))

/-- A coordinate lies between two successive splitting positions. The
least crossing is taken inside M, not by external induction on ω^M. -/
theorem groundInsertionSplits.crossing (hw : omegaSet w) (hT : groundLabelBlocks w T)
    (h : groundInsertionSplits w X U E) (hU : isSubset U T) {g i : M}
    (hg : functionGraph g w U) (hstart : ∀ e, isEmptySet e → graphAt g e b)
    (hchain : ∀ j, belongs j w → groundLabelChainAt w g j)
    (hN : graphAt E b N) (hi : belongs i w) (hni : isSubset N i) :
    ∃ j s v u, isSuccessor j s ∧ graphAt g j v ∧ graphAt g s u ∧
      (∀ k, graphAt E v k → isSubset k i) ∧ (∀ l, graphAt E u l → belongs i l) := by
  let φ : Code 4 := exQ (exQ (graphAtF 0 3 4 ⊓ (graphAtF 1 4 5 ⊓ belongsF 2 5)))
  obtain ⟨D,hD⟩ := ground_separate w φ ![g,E,i]
  have mem (s : M) : belongs s D ↔ belongs s w ∧
      ∃ u l, graphAt g s u ∧ graphAt E u l ∧ belongs i l := by
    simp only [hD, φ, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_graphAt, realize_belongs]
    rfl
  obtain ⟨r,hr,hir⟩ := hw.1.2 _ hi
  obtain ⟨d,hd,hgd,_⟩ := hg.2 _ hr
  obtain ⟨l,_,hl,_⟩ := h.1.2 _ hd
  obtain ⟨m,_,hm⟩ := (hT d).mp (hU _ hd)
  have hil := (h.2 _ _ hl).1 m hm i ((hchain r hr d hgd).1 m hm i ((hir i).mpr (.inr rfl)))
  obtain ⟨s,hs,hmin⟩ := ground_minimal ⟨r,(mem r).mpr ⟨hr,d,l,hgd,hl,hil⟩⟩
  obtain ⟨hs,u,y,hu,hy,hiy⟩ := (mem s).mp hs
  have hE : functionOn E U := ⟨w,h.1⟩
  rcases hw.zero_or_successor hs with h0 | ⟨j,hj,hjs⟩
  · obtain rfl := hg.single hs (hstart _ h0) hu
    obtain rfl := hE.single hN hy
    exact (ground_not_self i (hni _ hiy)).elim
  obtain ⟨v,hv,hv',_⟩ := hg.2 _ hj
  refine ⟨j,s,v,u,hjs,hv',hu,?_,fun _ hl => hE.single hy hl ▸ hiy⟩
  intro k hk
  have hkw := h.1.value hv hk
  apply ((hw.member_ordinal hkw).subset_iff_le (hw.member_ordinal hi)).mpr
  rcases ground_ordinal_compare (hw.member_ordinal hkw) (hw.member_ordinal hi) with hlt | heq | hgt
  · exact .inl hlt
  · exact .inr heq
  · exact (hmin _ ((hjs j).mpr (.inr rfl)) ((mem _).mpr ⟨hj,v,k,hv',hk,hgt⟩)).elim

/-- The branch-selection part of insertion.  The real z is quantified
*after* q and N.  The witness pair belongs to the original closed section. -/
theorem groundLabelLarge.insertion_branch (hw : omegaSet w) (hX : groundFunctions X w w)
    (h : groundLabelLarge w X R p) (hcl : groundLabelSectionClosed w X R p)
    (ha : functionGraph a w w) :
    ∃ q N, groundMonPlus w q ∧ belongs N w ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ x y, belongs x X ∧ belongs y X ∧ atomLookup R p x y ∧
          groundInsertionBound w a z x N := by
  obtain ⟨T,hT⟩ := ground_label_blocks hw
  obtain ⟨U,hU⟩ := h.certificate hw hX hT
  obtain ⟨E,hE⟩ := hU.insertion_splits hT
  obtain ⟨b,hb⟩ := hU.2.1
  obtain ⟨N,hN,hbN,_⟩ := hE.1.2 _ hb
  obtain ⟨q,hq,hd⟩ := hE.delay hw hX (embeds.of_subset hU.1 (hT.countable hw)) hb ha
  refine ⟨q,N,hq,hN,fun z hz hmono hgap => ?_⟩
  obtain ⟨g,hg,hstart,hchain,hedge⟩ := hE.chain hw hT hU.1 hb (hd _ hgap)
  obtain ⟨x,y,hx,hy,hlim⟩ := hU.limit hw hX hT hg hchain
  refine ⟨x,y,hx,hy,hcl _ _ hx hy ?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,hv',_⟩ := hg.2 _ hi
    obtain ⟨m,_,hm⟩ := (hT _).mp (hU.1 _ hv)
    have him := (hchain _ hi _ hv').1 _ hm
    obtain ⟨s,t,hs,ht,hst,hcell⟩ := (hU.2.2 _ hv).1
    obtain ⟨hxs,hyt⟩ := (hlim i v hv').agree hX hm hx hy hs ht hcell
    exact ⟨s,t,hs,ht,hst,fun j hj => hxs _ (him _ hj),fun j hj => hyt _ (him _ hj)⟩
  intro i hi hni
  obtain ⟨j,s,v,u,hjs,hv,hu,hki,hil⟩ := hE.crossing hw hT hU.1 hg hstart hchain hbN hi hni
  obtain ⟨k,l,n,t,hk,hl,ht,hjump,hwin⟩ := hedge j s v u hjs hv hu
  have hn := (show functionOn a w from ⟨w,ha⟩).domain ht
  by_cases hin : belongs i n
  · obtain ⟨v',_,hzn,_⟩ := hz.2 _ hn
    have hv't : isSubset v' t := by
      -- To use z(n) ≤ a(n) even if n lies past the next split, we
      -- retain the left endpoint inequality as a separate edge field.
      exact hwin.1 _ _ hzn ht
    have hkw := hE.1.value ((show functionOn E U from ⟨w,hE.1⟩).domain hk) hk
    refine .inr ⟨k,hkw,hki _ hk,fun u' c hu' hc => ?_⟩
    have htc := hjump.2.2 x y hx hy (hlim s u hu) c hc
    exact fun r hr => (hw.member_ordinal (((hX _).mp hx).value hkw hc)).1 _ htc _
      (hv't _ (hmono i n u' v' hin hu' hzn r hr))
  · have hle : isSubset n i := by
      apply ((hw.member_ordinal hn).subset_iff_le (hw.member_ordinal hi)).mpr
      rcases ground_ordinal_compare (hw.member_ordinal hn) (hw.member_ordinal hi) with h|h|h
      · exact .inl h
      · exact .inr h
      · exact (hin h).elim
    exact .inl (hwin.2 _ hle (hil _ hl))

/-- The projection bound suffices for the label formulation: wherever
the parameter does not yet cover z, the one mark required by the test does. -/
theorem groundInsertionBound.transfer (h : groundInsertionBound w a z x N)
    (hw : omegaSet w) (hx : functionGraph x w w) {L : M} (hd : groundLabelDemand w d r L x y) :
    ∀ i, belongs i w → isSubset N i → isSubset L i →
      ∃ m k, isSuccessor i m ∧ groundLabelMark d r m k ∧
        (groundLabelBelow z i a i ∨ groundLabelBelow z i y k) := by
  intro i hi hni hli
  obtain ⟨m,k,hm,hk,hcover⟩ := hd _ hi hli
  refine ⟨m,k,hm,hk,?_⟩
  rcases h _ hi hni with ha|⟨j,hjw,hj,hz⟩
  · exact .inl ha
  · have hjm := (hm _).mpr (show belongs j i ∨ j = i from by
      exact ((hw.member_ordinal hjw).subset_iff_le (hw.member_ordinal hi)).mp hj)
    obtain ⟨b,_,hb,_⟩ := hx.2 _ hjw
    exact .inr fun u v hu hv t ht => (hcover _ hjm b v hb hv) _ (hz u b hu hb _ ht)

end Michael.Internal

