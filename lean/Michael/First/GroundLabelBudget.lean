module

public import Michael.First.GroundLabelWalk
public import Michael.First.GroundLabelDecisions

/-!
# Bounds on the values read along the finite part of the fusion tree

Once a depth or child index reaches the prescribed cutoff, the next
condition can only decide values in the slalom of the parent state.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelBarrier (R B W h I k j Q : M) : Prop :=
  ∀ i b, graphAt h i b → (¬ belongs k b ∨ ¬ belongs j b) → ∀ r a, groundDecision R Q B W i r a → ∀
    V, graphAt I i V → belongs a V

def groundLabelBarrierF (R B W h I k j Q : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF h.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (impQ
    ((notQ (belongsF k.castSucc.castSucc (Fin.last (n+1))) ⊔ notQ (belongsF j.castSucc.castSucc
    (Fin.last (n+1))))) (allQ (allQ (impQ (groundDecisionF (l4 R) (l4 Q) (l4 B) (l4 W) (l3
    (Fin.last n)) (Fin.last (n+2)).castSucc (Fin.last (n+3))) (allQ (impQ (graphAtF (l5 I) (l4
    (Fin.last n)) (Fin.last (n+4))) (belongsF (Fin.last (n+3)).castSucc (Fin.last (n+4)))))))))))

theorem realize_groundLabelBarrier (R B W h I k j Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelBarrierF R B W h I k j Q).Realize env vec ↔ groundLabelBarrier (vec R) (vec B)
      (vec W) (vec h) (vec I) (vec k) (vec j) (vec Q) := by
  simp only [groundLabelBarrierF, groundLabelBarrier, allQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, realize_graphAt, realize_belongs, realize_groundDecision,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelLive (w A d X S F x r b k : M) : Prop :=
  belongs k b ∧ ∃ t y Q v V Z, functionGraph t k b ∧ groundLabelWalk S F x t k y ∧ groundLabelTag
    y Q v k ∧ groundLabelCone w X F y V ∧ groundLabelCondition w A d X Z ∧ isSubset Z r ∧ isSubset
    Z V

def groundLabelLiveF (w A d X S F x r b k : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  belongsF k b ⊓ exQ (exQ (exQ (exQ (exQ (exQ (functionGraphF (l5 (Fin.last n)) (l6 k) (l6 b) ⊓
    (groundLabelWalkF (l6 S) (l6 F) (l6 x) (l5 (Fin.last n)) (l6 k) (l4 (Fin.last (n+1))) ⊓
    (groundLabelTagF (l4 (Fin.last (n+1))) (l3 (Fin.last (n+2))) (Fin.last
    (n+3)).castSucc.castSucc (l6 k) ⊓ (groundLabelConeF (l6 w) (l6 X) (l6 F) (l4 (Fin.last (n+1)))
    (Fin.last (n+4)).castSucc ⊓ (groundLabelConditionF (l6 w) (l6 A) (l6 d) (l6 X) (Fin.last
    (n+5)) ⊓ (isSubsetF (Fin.last (n+5)) (l6 r) ⊓ isSubsetF (Fin.last (n+5)) (Fin.last
    (n+4)).castSucc)))))))))))

theorem realize_groundLabelLive (w A d X S F x r b k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLiveF w A d X S F x r b k).Realize env vec ↔ groundLabelLive (vec w) (vec A) (vec
      d) (vec X) (vec S) (vec F) (vec x) (vec r) (vec b) (vec k) := by
  simp only [groundLabelLiveF, groundLabelLive, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_belongs, realize_functionGraph, realize_groundLabelWalk,
    realize_groundLabelTag, realize_groundLabelCone, realize_groundLabelCondition,
    realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelColumn (S F x U i c t V : M) : Prop :=
  embeds V c ∧ ∀ y C I Z, groundLabelPath S F x t y → atomLookup U y C I → graphAt I i Z → Z = V

def groundLabelColumnF (S F x U i c t V : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  embedsF V c ⊓ allQ (allQ (allQ (allQ (impQ (groundLabelPathF (l4 S) (l4 F) (l4 x) (l4 t) (l3
    (Fin.last n))) (impQ (atomLookupF (l4 U) (l3 (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc
    (Fin.last (n+2)).castSucc) (impQ (graphAtF (Fin.last (n+2)).castSucc (l4 i) (Fin.last (n+3)))
    (sameF (Fin.last (n+3)) (l4 V))))))))

theorem realize_groundLabelColumn (S F x U i c t V : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelColumnF S F x U i c t V).Realize env vec ↔ groundLabelColumn (vec S) (vec F) (vec
      x) (vec U) (vec i) (vec c) (vec t) (vec V) := by
  simp only [groundLabelColumnF, groundLabelColumn, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_embeds,
    realize_groundLabelPath, realize_atomLookup, realize_graphAt, realize_same, Fin.snoc_last,
    Fin.snoc_castSucc]

structure groundLabelBudget (R w B W g h S F U : M) : Prop where
  rows : functionOn U S
  slalom : ∀ y, belongs y S → ∃ C I, atomLookup U y C I ∧ groundSlalom w g I
  bound : ∀ y j z Q v k C I, groundLabelEdge F y j z → groundLabelTag z Q v k →
    atomLookup U y C I → groundLabelBarrier R B W h I k j Q

variable [M ⊨ ZFC.theory]
  {w A d X D R H E S J L F C P Q V G v j k s t x y f b i z U e g h B W r a c : M}

theorem groundLabelBudget.track (run : groundLabelRun w A d X D H E S J L F)
    (hr : groundInclusionOrder D R) (ht : groundDecisionTable R P w B W)
    (lim : groundLabelBudget R w B W g h S F U) (hh : groundWidth w h)
    (hx : belongs x S) (htag : groundLabelTag x P v e) (he : isEmptySet e)
    (hq : groundLabelCone w X F x Q)
    (hi : belongs i w) (hb : graphAt h i b) (ha : groundDecision R Q B W i r a) :
    ∃ t, groundFiniteSequence t b b ∧ ∃ y C I V, groundLabelPath S F x t y ∧
      atomLookup U y C I ∧ graphAt I i V ∧ belongs a V := by
  have hw := run.space.1
  have ord : groundLabelOrder w A d X D R := ⟨run.space,run.carrier,hr⟩
  have ho := ord.order.preorder
  have hqp := (hr.at_iff Q P).mpr
    ⟨(run.carrier _).mpr (run.condition hx hq),(run.states.info hx htag).1,
      run.cone_below hx htag hq⟩
  have hbw := hh.1.value hi hb
  have hrow := (ht.strengthen ho hqp) i hi
  obtain ⟨hrd,_,hrq⟩ := (hr.at_iff _ _).mp ha.1
  by_contra hn
  have ind := ground_omega_induction hw (groundLabelLiveF 0 1 2 3 4 5 6 7 8 9)
    ![w,A,d,X,S,F,x,r,b]
  simp only [realize_groundLabelLive] at ind
  have bad : groundLabelLive w A d X S F x r b b := by
    apply ind _ _ b hbw
    · intro j hj
      obtain rfl := he.unique hj
      have hew := (run.states.info hx htag).2.2.2
      have heb : belongs e b := by
        rcases ground_ordinal_compare (hw.member_ordinal hew) (hw.member_ordinal hbw)
            with h' | h' | h'
        · exact h'
        · exact (hh.2.1 i b hb (h' ▸ he)).elim
        · exact (he _ h').elim
      have h0 : functionGraph e e b :=
        ⟨fun a ha => (he a ha).elim,fun a ha => (he a ha).elim⟩
      exact ⟨heb,e,x,P,v,Q,r,h0,.start F hx he,htag,hq,(run.carrier _).mp hrd,
        fun _ h' => h',hrq⟩
    · intro k hk ih l hl
      obtain ⟨hkb,t,y,T,v',V,Z,htt,hwalk,hy,hV,hZ,hzr,hzv⟩ := ih
      have hys := hwalk.endpoint
      obtain ⟨j,z,V',Z',hed,hV',hZ',hzz,hzv'⟩ := run.child hys hV hZ hzv
      obtain ⟨T',u,_,_,hz,hl',_⟩ := run.edge hy hed
      obtain rfl := hl.unique hl'
      have hzs := run.forward _ _ _ hys hed
      have hvt := run.cone_below hzs hz hV'
      have hz'd := (run.carrier _).mpr hZ'
      have hz'r := (hr.at_iff _ _).mpr
        ⟨hz'd,hrd,fun x hx => hzr _ (hzz x hx)⟩
      have hz't := (hr.at_iff _ _).mpr
        ⟨hz'd,(run.states.info hzs hz).1,fun x hx => hvt _ (hzv' x hx)⟩
      obtain ⟨s,a',hs,ha'⟩ := hrow.2 _ (ho.2.2 _ _ _ hz'r ha.1)
      obtain rfl := hrow.1 _ _ _ _ ha ha'
        ⟨s,ho.2.2 _ _ _ hs hz'r,ho.1 _ ((hr.at_iff _ _).mp hs).1⟩
      have hat : groundDecision R T' B W i s a := ⟨ho.2.2 _ _ _ hs hz't,ha'.2⟩
      obtain ⟨C,I,hui,hI⟩ := lim.slalom _ hys
      obtain ⟨Y,hY,_⟩ := hI.1.entry hi
      have guard : ¬ (¬ belongs l b ∨ ¬ belongs j b) := fun h' => hn
        ⟨t,⟨k,hkb,htt⟩,y,C,I,Y,⟨k,⟨b,htt⟩,hwalk⟩,hui,hY,
          lim.bound _ _ _ _ _ _ _ _ hed hz hui _ _ hb h' _ _ hat _ hY⟩
      have hlb : belongs l b := Classical.byContradiction fun h' => guard (.inl h')
      have hjb : belongs j b := Classical.byContradiction fun h' => guard (.inr h')
      obtain ⟨s',hs',hts,hj⟩ := ground_append_function hl htt hjb
      exact ⟨hlb,s',z,T',u,V',Z',hs',.append run hwalk hk ⟨b,htt⟩ hl ⟨b,hs'⟩ hts hj hed,
        hz,hV',hZ',fun x hx => hzr _ (hzz x hx),hzv'⟩
  exact ground_not_self b bad.1

theorem groundLabelBudget.column (run : groundLabelRun w A d X D H E S J L F)
    (lim : groundLabelBudget R w B W g h S F U) (x : M)
    (hi : belongs i w) (hc : graphAt g i c) (ht : groundFiniteSequence t w w) :
    ∃ V, groundLabelColumn S F x U i c t V := by
  by_cases hn : ∃ y, groundLabelPath S F x t y
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨C,I,hI,hsl⟩ := lim.slalom y hy.choose_spec.2.endpoint
    obtain ⟨V,hV,_⟩ := hsl.1.entry hi
    refine ⟨V,hsl.2 _ _ hV _ hc,?_⟩
    intro z C' I' Z hz hi' hz'
    obtain rfl := hy.unique run ht hz
    obtain ⟨rfl,rfl⟩ := lim.rows.atom_single hI hi'
    exact hsl.1.single hz' hV
  obtain ⟨e,_,he⟩ := run.space.1.1.1
  exact ⟨e,embeds.subset (fun i hi => (he _ hi).elim),
    fun z _ _ _ hz => (hn ⟨z,hz⟩).elim⟩

theorem groundLabelBudget.thin (run : groundLabelRun w A d X D H E S J L F)
    (hr : groundInclusionOrder D R) (ht : groundDecisionTable R P w B W)
    (lim : groundLabelBudget R w B W g h S F U) (hg : groundWidth w g) (hh : groundWidth w h)
    (hsq : ∀ i a c, graphAt f i a → graphAt g i c →
      ∀ W, groundProduct W c c → embeds W a)
    (hpath : ∀ i c b, graphAt g i c → graphAt h i b →
      ∀ T, groundSequences T b b → embeds T c)
    (hx : belongs x S) (htag : groundLabelTag x P v e) (he : isEmptySet e)
    (hq : groundLabelCone w X F x Q) : groundThinRows R Q w B W f := by
  intro i hi a ha Y hY
  have hw := run.space.1
  obtain ⟨c,_,hc,_⟩ := hg.1.2 i hi
  obtain ⟨b,hb,hb',_⟩ := hh.1.2 i hi
  obtain ⟨T,hT,_⟩ := ground_bounded_sequences hw hb b
  obtain ⟨N,hN,_⟩ := ground_product c c
  obtain ⟨G,hG,hcol⟩ := ground_uniformize T
    (groundLabelColumnF 0 1 2 3 4 5 6 7) ![S,F,x,U,i,c] (by
      intro t ht'
      obtain ⟨k,hk,hkt⟩ := (hT _).mp ht'
      simp only [realize_groundLabelColumn]
      exact lim.column run x hi hc
        ⟨k,hw.transitive _ hb _ hk,hkt.widen (hw.transitive _ hb)⟩)
  simp only [realize_groundLabelColumn] at hcol
  apply embeds.trans _ (hsq _ _ _ ha hc N hN)
  apply embeds_indexed_union_product hN (hpath _ _ _ hc hb' T hT) hG
    (fun t _ V hV => (hcol _ _ hV).1)
  intro z hz
  obtain ⟨r,hrz⟩ := (hY _).mp hz
  obtain ⟨t,htt,y,C,I,V,hy,hi',hv,hzv⟩ := lim.track run hr ht hh hx htag he hq hi hb' hrz
  have htT := (hT _).mpr htt
  obtain ⟨V',hv',_⟩ := hG.entry htT
  obtain rfl := (hcol _ _ hv').2 _ _ _ _ hy hi' hv
  exact ⟨t,htT,V,hv',hzv⟩

end Michael.Internal
