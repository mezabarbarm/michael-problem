module

public import Michael.First.GroundInsertionLevel

/-!
# Uniform insertion for the internal order of binary labels

One delay works for all internally finite tests on every nonempty slice.
The delay and starting coordinate are chosen before the target. The
resulting intersection is a condition, not just a nonempty closed set.

This is the order-theoretic refinement; translation to forcing names,
iteration and the final statement about models are separate.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

def groundInsertionLocal (w X A d P a N p q : M) : Prop :=
  groundMonPlus w q ∧ ∀ s v, pairCode p s v → groundLabelIndependent v →
    ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
      ∀ Q, groundLabelInserted w A d a z N P Q → groundLabelHits Q s →
        ∀ W, groundLabelSlice Q s W → groundLabelTest w A d X v W

variable [M ⊨ ZFC.theory] {w X A d P v a N q p s D R : M}

set_option maxHeartbeats 1400000 in
theorem groundLabelCondition.insertion_delay (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (ha : functionGraph a w w) (N : M) :
    ∃ q, groundMonPlus w q ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∀ Q, groundLabelInserted w A d a z N P Q → (∃ y, belongs y Q) → groundLabelTest w A d X v Q := by
  let φ : Code 10 := groundMonPlusF 0 9 ⊓ allQ (impQ (functionGraphF 10 0 0)
    (impQ (groundUltraMonoF 10) (impQ (groundGapF 0 10 6 9)
    (impQ (groundInsertionWindowF 0 6 10 8 9)
    (allQ (impQ (groundLabelInsertedF 0 2 3 6 10 7 4 11)
    (impQ (exQ (belongsF 12 11)) (groundLabelTestF 0 2 3 1 5 11))))))))
  have eqv (k r : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,X,A,d,P,v,a,N] k) r) ↔
      groundInsertionLevel w X A d P v a N k r := by
    simp only [φ, groundInsertionLevel, allQ, exQ, impQ, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_groundMonPlus, realize_functionGraph, realize_groundUltraMono, realize_groundGap,
      realize_groundInsertionWindow, realize_groundLabelInserted, realize_belongs, realize_groundLabelTest]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize w φ ![w,X,A,d,P,v,a,N] (by
    intro k hk
    obtain ⟨r,hr⟩ := H.insertion_level L hv hi ha hk N
    exact ⟨r,(eqv k r).mpr hr⟩)
  simp only [eqv] at he
  obtain ⟨q,hq,hf⟩ := ground_insertion_diagonal L.1 hF (fun _ _ h => (he _ _ h).1.1)
  refine ⟨q,hq,fun z hz hm hg => ?_⟩
  obtain ⟨e,hew,_⟩ := L.1.1.1
  obtain ⟨k,c,_,hc,_,hwin⟩ := hg e hew
  have hk := (show functionOn q w from ⟨w,hq.1⟩).domain hc
  obtain ⟨r,hr,_⟩ := hF.entry hk
  have hr' := he _ _ hr
  obtain ⟨hevent,hdiag⟩ := hf _ _ hr
  have hw : groundInsertionWindow w a z k q :=
    ⟨c,hc,fun i _ hki hic x y => hwin i x y hki hic⟩
  exact hr'.2 z hz hm (hg.restrict_delay L.1 hq.1 hr'.1.1 hevent)
    (hw.lower L.1 hk hr'.1.1 hdiag)

theorem groundLabelCondition.insertion_local (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hs : groundFiniteSequence s w w)
    (hv : groundFiniteSequence v A w) (ha : functionGraph a w w) (hp : pairCode p s v) (N : M) :
    ∃ q, groundInsertionLocal w X A d P a N p q := by
  by_cases hc : groundLabelIndependent v ∧ groundLabelHits P s
  · obtain ⟨T,hT,_⟩ := ground_label_slice P s
    obtain ⟨q,hq,hpass⟩ := (H.slice L hs hc.2 hT).insertion_delay L hv hc.1 ha N
    refine ⟨q,hq,?_⟩
    intro s' v' hp' _ z hz hm hg Q hQ hhit W hW
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    refine hpass z hz hm hg W ?_ (hW.nonempty hhit)
    intro y
    rw [hW y,hT y,hQ y]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  · obtain ⟨q,hq,_⟩ := ground_monotone_envelope L.1 ha
    refine ⟨q,hq,?_⟩
    rintro s' v' hp' hi z _ _ _ Q hQ ⟨y,hy,hsy⟩
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact (hc ⟨hi,y,hQ.subset _ hy,hsy⟩).elim

set_option maxHeartbeats 1400000 in
/-- For prescribed N the inserted family is rich, including the case
when it is empty. One extra delay ensures nonemptiness for a chosen N. -/
theorem groundLabelCondition.insertion_rich (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (ha : functionGraph a w w) (N : M)
    {g : M} (hg : functionGraph g w w) :
    ∃ q, groundMonPlus w q ∧ groundUltraAbove q g ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∀ Q, groundLabelInserted w A d a z N P Q → groundLabelRich w A d X Q := by
  obtain ⟨S,hS,_⟩ := ground_sequences w L.1
  obtain ⟨T,hT,_⟩ := ground_sequences A L.1
  obtain ⟨C,hC,_⟩ := ground_product S T
  obtain ⟨E,hE,_⟩ := ground_product w w
  have he := hC.embeds hE (hS.countable L.1 (embeds.refl w)) (hT.countable L.1 ⟨d,L.index⟩)
  have hcw := he.trans (L.1.indexSize.square hE)
  let φ : Code 9 := groundMonPlusF 0 8 ⊓ allQ (allQ (impQ (pairCodeF 7 9 10)
    (impQ (groundLabelIndependentF 10) (allQ (impQ (functionGraphF 11 0 0)
    (impQ (groundUltraMonoF 11) (impQ (groundGapF 0 11 5 8)
    (allQ (impQ (groundLabelInsertedF 0 2 3 5 11 6 4 12) (impQ (groundLabelHitsF 12 9)
    (allQ (impQ (groundLabelSliceF 12 9 13) (groundLabelTestF 0 2 3 1 10 13)))))))))))))
  have eqv (p r : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,X,A,d,P,a,N] p) r) ↔
      groundInsertionLocal w X A d P a N p r := by
    simp only [φ, groundInsertionLocal, allQ, impQ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_groundMonPlus, realize_pairCode, realize_groundLabelIndependent,
      realize_functionGraph, realize_groundUltraMono, realize_groundGap, realize_groundLabelInserted,
      realize_groundLabelHits, realize_groundLabelSlice, realize_groundLabelTest]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize C φ ![w,X,A,d,P,a,N] (by
    intro p hp
    obtain ⟨s,hs,v,hv,hp⟩ := (hC p).mp hp
    obtain ⟨r,hr⟩ := H.insertion_local L ((hS s).mp hs) ((hT v).mp hv) ha hp N
    exact ⟨r,(eqv p r).mpr hr⟩)
  simp only [eqv] at hf
  obtain ⟨q,hq,hqg,hq'⟩ := ground_insertion_countable L.1 hcw hF (fun _ _ h => (hf _ _ h).1.1) hg
  refine ⟨q,hq,hqg,fun z hz hm hgap Q hQ v hv hi s hs hhit W hW => ?_⟩
  obtain ⟨p,hp⟩ := pairCode_exists s v
  obtain ⟨r,hr,_⟩ := hF.entry ((hC p).mpr ⟨s,(hS s).mpr hs,v,(hT v).mpr hv,hp⟩)
  have hloc := hf _ _ hr
  exact hloc.2 s v hp hi z hz hm (hgap.restrict_delay L.1 hq.1 hloc.1.1 (hq' _ _ hr)) Q hQ hhit W hW

/-- Uniform insertion refinement inside every model of ZFC. -/
theorem groundLabelCondition.insertion (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (ha : functionGraph a w w) :
    ∃ q N, groundMonPlus w q ∧ belongs N w ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ Q, groundLabelInserted w A d a z N P Q ∧ groundLabelCondition w A d X Q := by
  obtain ⟨e,_,he⟩ := L.1.1.1
  obtain ⟨hv,hi⟩ := groundLabelRequest.empty (A := A) L.1 he
  obtain ⟨g,N,hg,hN,hne⟩ := H.insertion_test L hv hi ha
  obtain ⟨q,hq,hqg,hrich⟩ := H.insertion_rich L ha N hg.1
  refine ⟨q,N,hq,hN,fun z hz hm hgap => ?_⟩
  obtain ⟨Q,hQ,hcl,hex,_⟩ := hne z hz hm (hgap.shorten_delay L.1 hq.1 hg.1 hqg)
  exact ⟨Q,hQ,hcl,hex,hrich z hz hm hgap Q hQ⟩

/-- Order-theoretic form: one stronger condition has every labelling
in the insertion field, with the same prescribed threshold. -/
theorem groundLabelOrder.insertion (H : groundLabelOrder w A d X D R)
    (hp : belongs P D) (ha : functionGraph a w w) :
    ∃ q N, groundMonPlus w q ∧ belongs N w ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ Q, graphAt R Q P ∧ ∀ y, belongs y Q → groundLabelInsert w A d a z N y := by
  obtain ⟨q,N,hq,hN,hins⟩ := ((H.2.1 _).mp hp).insertion H.1 ha
  refine ⟨q,N,hq,hN,fun z hz hm hg => ?_⟩
  obtain ⟨Q,hQ,hc⟩ := hins z hz hm hg
  exact ⟨Q,(H.2.2.at_iff Q P).mpr ⟨(H.2.1 Q).mpr hc,hp,hQ.subset⟩,fun y hy => ((hQ y).mp hy).2⟩

end Michael.Internal

