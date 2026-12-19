module

public import Michael.First.GroundLabelMaster
public import Michael.Forcing.GroundProper

/-!
# Properness of the first forcing component over an arbitrary ground model

The choice of a center depends only on a condition and a request list.
For each pair consisting of a condition and a dense test we collect a
countable set of approximating children. These are precisely the two
parameters needed by the closure operation.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelChosen (Y P v C : M) : Prop :=
  ∃ a, pairCode a P v ∧ graphAt Y a C

def groundLabelChosenF (Y P v C : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) P.castSucc v.castSucc ⊓ graphAtF Y.castSucc (Fin.last n) C.castSucc)

theorem realize_groundLabelChosen (Y P v C : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelChosenF Y P v C).Realize env vec ↔ groundLabelChosen (vec Y) (vec P) (vec v) (vec
      C) := by
  simp only [groundLabelChosenF, groundLabelChosen, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelChoose (w A d X a C : M) : Prop :=
  ∃ P v, pairCode a P v ∧ groundLabelCenter w A d X v P C

def groundLabelChooseF (w A d X a C : Fin n) : Code n :=
  exQ (exQ (pairCodeF a.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
    groundLabelCenterF w.castSucc.castSucc A.castSucc.castSucc d.castSucc.castSucc
    X.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc C.castSucc.castSucc))

theorem realize_groundLabelChoose (w A d X a C : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelChooseF w A d X a C).Realize env vec ↔ groundLabelChoose (vec w) (vec A) (vec d)
      (vec X) (vec a) (vec C) := by
  simp only [groundLabelChooseF, groundLabelChoose, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_groundLabelCenter, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelPick (D Y J P G z Q : M) : Prop :=
  ∃ j m s v C, pairCode z j m ∧ atomLookup J j s v ∧ groundLabelChosen Y P v C ∧
    groundLabelRefinement D D G P C s m Q

def groundLabelPickF (D Y J P G z Q : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (exQ (pairCodeF (l5 z) (l4 (Fin.last n)) (l3 (Fin.last (n+1))) ⊓ (atomLookupF
    (l5 J) (l4 (Fin.last n)) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc ⊓
    (groundLabelChosenF (l5 Y) (l5 P) (Fin.last (n+3)).castSucc (Fin.last (n+4)) ⊓
    groundLabelRefinementF (l5 D) (l5 D) (l5 G) (l5 P) (Fin.last (n+4)) (Fin.last
    (n+2)).castSucc.castSucc (l3 (Fin.last (n+1))) (l5 Q))))))))

theorem realize_groundLabelPick (D Y J P G z Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPickF D Y J P G z Q).Realize env vec ↔ groundLabelPick (vec D) (vec Y) (vec J)
      (vec P) (vec G) (vec z) (vec Q) := by
  simp only [groundLabelPickF, groundLabelPick, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_atomLookup, realize_groundLabelChosen,
    realize_groundLabelRefinement, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelWitnesses (w A D Y P G B : M) : Prop :=
  ∀ v, groundLabelRequest w A v → ∀ C, groundLabelChosen Y P v C → ∀ s, groundFiniteSequence s w w
    → ∀ j, belongs j w → ∃ Q, groundLabelRefinement D B G P C s j Q

def groundLabelWitnessesF (w A D Y P G B : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (groundLabelRequestF w.castSucc A.castSucc (Fin.last n)) (allQ (impQ
    (groundLabelChosenF Y.castSucc.castSucc P.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1))) (allQ (impQ (groundFiniteSequenceF (Fin.last (n+2)) (l3 w) (l3 w)) (allQ (impQ
    (belongsF (Fin.last (n+3)) (l4 w)) (exQ (groundLabelRefinementF (l5 D) (l5 B) (l5 G) (l5 P)
    (l3 (Fin.last (n+1))) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc (Fin.last
    (n+4)))))))))))

theorem realize_groundLabelWitnesses (w A D Y P G B : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWitnessesF w A D Y P G B).Realize env vec ↔ groundLabelWitnesses (vec w) (vec A)
      (vec D) (vec Y) (vec P) (vec G) (vec B) := by
  simp only [groundLabelWitnessesF, groundLabelWitnesses, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_groundLabelRequest, realize_groundLabelChosen, realize_groundFiniteSequence,
    realize_belongs, realize_groundLabelRefinement, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelArguments (D R e o t P G : M) : Prop :=
  graphAt t e P ∧ graphAt t o G ∧ belongs P D ∧ groundDense D R G

def groundLabelArgumentsF (D R e o t P G : Fin n) : Code n :=
  graphAtF t e P ⊓ (graphAtF t o G ⊓ (belongsF P D ⊓ groundDenseF D R G))

theorem realize_groundLabelArguments (D R e o t P G : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelArgumentsF D R e o t P G).Realize env vec ↔ groundLabelArguments (vec D) (vec R)
      (vec e) (vec o) (vec t) (vec P) (vec G) := by
  simp only [groundLabelArgumentsF, groundLabelArguments, BoundedFormula.realize_inf,
    realize_graphAt, realize_belongs, realize_groundDense]

def groundLabelOutputs (w A D R Y e o t B : M) : Prop :=
  embeds B w ∧ isSubset B D ∧ ∀ P G, groundLabelArguments D R e o t P G → groundLabelWitnesses w A
    D Y P G B

def groundLabelOutputsF (w A D R Y e o t B : Fin n) : Code n :=
  embedsF B w ⊓ (isSubsetF B D ⊓ allQ (allQ (impQ (groundLabelArgumentsF D.castSucc.castSucc
    R.castSucc.castSucc e.castSucc.castSucc o.castSucc.castSucc t.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) (groundLabelWitnessesF w.castSucc.castSucc A.castSucc.castSucc
    D.castSucc.castSucc Y.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
    B.castSucc.castSucc))))

theorem realize_groundLabelOutputs (w A D R Y e o t B : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelOutputsF w A D R Y e o t B).Realize env vec ↔ groundLabelOutputs (vec w) (vec A)
      (vec D) (vec R) (vec Y) (vec e) (vec o) (vec t) (vec B) := by
  simp only [groundLabelOutputsF, groundLabelOutputs, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_embeds, realize_isSubset,
    realize_groundLabelArguments, realize_groundLabelWitnesses, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X D R H E S J Y L F P Q V G v x i e o U t B C Z : M}

def groundLabelSelector (w A d X D Y : M) : Prop :=
  ∀ P, belongs P D → ∀ v, groundLabelRequest w A v →
    ∃! C, groundLabelChosen Y P v C ∧ groundLabelCenter w A d X v P C

variable [M ⊨ ZFC.theory]

theorem groundLabelOrder.selector (h : groundLabelOrder w A d X D R) :
    ∃ Y, groundLabelSelector w A d X D Y ∧
      ∀ P v C C', groundLabelChosen Y P v C → groundLabelChosen Y P v C' → C = C' := by
  obtain ⟨V,hV⟩ := ground_label_parts h.1.1 A
  obtain ⟨S,hS,_⟩ := ground_product D V
  obtain ⟨Y,hY,he⟩ := ground_uniformize S (groundLabelChooseF 0 1 2 3 4 5) ![w,A,d,X] (by
    intro a ha
    simp only [realize_groundLabelChoose]
    obtain ⟨P,hp,v,hv,ha⟩ := (hS _).mp ha
    obtain ⟨ht,hi⟩ := (hV _).mp hv
    obtain ⟨C,hc⟩ := ((h.2.1 _).mp hp).center h.1 ht hi
    exact ⟨C,P,v,ha,hc⟩)
  simp only [realize_groundLabelChoose] at he
  have hu (P v C C' : M) (hc : groundLabelChosen Y P v C)
      (hc' : groundLabelChosen Y P v C') : C = C' := by
    obtain ⟨a,ha,hc⟩ := hc
    obtain ⟨b,hb,hc'⟩ := hc'
    obtain rfl := ha.unique hb
    exact hY.single hc hc'
  refine ⟨Y,?_,hu⟩
  intro P hp v hv
  obtain ⟨a,ha⟩ := pairCode_exists P v
  obtain ⟨C,hc,_⟩ := hY.entry ((hS _).mpr ⟨P,hp,v,(hV _).mpr hv,ha⟩)
  obtain ⟨_,_,ha',hcen⟩ := he _ _ hc
  obtain ⟨rfl,rfl⟩ := ha.inj ha'
  exact ⟨C,⟨⟨a,ha,hc⟩,hcen⟩,fun C' h => hu _ _ _ _ h.1 ⟨a,ha,hc⟩⟩

theorem groundLabelOrder.witnesses (h : groundLabelOrder w A d X D R)
    (hy : groundLabelSelector w A d X D Y)
    (hu : ∀ P v C C', groundLabelChosen Y P v C → groundLabelChosen Y P v C' → C = C')
    (hp : belongs P D) (hg : groundDense D R G) :
    ∃ B, embeds B w ∧ isSubset B D ∧ groundLabelWitnesses w A D Y P G B := by
  obtain ⟨J,hJ⟩ := ground_label_schedule h.1
  obtain ⟨W,hW,_⟩ := ground_product w w
  obtain ⟨f,hf,he⟩ := ground_uniformize W (groundLabelPickF 0 1 2 3 4 5 6) ![D,Y,J,P,G] (by
    intro z hz
    simp only [realize_groundLabelPick]
    obtain ⟨j,hj,m,hm,hz⟩ := (hW _).mp hz
    obtain ⟨s,v,hj',hs,hv⟩ := hJ.2.1 j hj
    obtain ⟨C,⟨hc,hc'⟩,_⟩ := hy _ hp _ hv
    obtain ⟨Q,hq⟩ := hc'.refine h hp hv hg hs hm
    exact ⟨Q,j,m,s,v,C,hz,hj',hc,hq⟩)
  simp only [realize_groundLabelPick] at he
  obtain ⟨B,hB,_⟩ := hf.range
  refine ⟨B,(hf.onto hB).reverse.trans
    (embeds_pairs_omega h.1.1 fun p hp => (hW p).mp hp),?_,?_⟩
  · intro Q hq
    obtain ⟨z,hz⟩ := (hB Q).mp hq
    obtain ⟨_,_,_,_,_,_,_,_,hq⟩ := he _ _ hz
    exact hq.1
  · intro v hv C hc s hs m hm
    obtain ⟨j,hj⟩ := hJ.2.2 _ _ hs hv
    obtain ⟨z,hz⟩ := pairCode_exists j m
    have hjw := hJ.1.domain hj.choose_spec.2
    obtain ⟨Q,hq,_⟩ := hf.entry ((hW _).mpr ⟨j,hjw,m,hm,hz⟩)
    obtain ⟨_,_,_,_,_,hz',hj',hc',hQ⟩ := he _ _ hq
    obtain ⟨rfl,rfl⟩ := hz.inj hz'
    obtain ⟨rfl,rfl⟩ := hJ.1.atom_single hj hj'
    obtain rfl := hu _ _ _ _ hc hc'
    exact ⟨Q,hQ.1,(hB _).mpr ⟨z,hq⟩,hQ.2.2⟩

theorem groundLabelOrder.outputs (h : groundLabelOrder w A d X D R)
    (hy : groundLabelSelector w A d X D Y)
    (hu : ∀ P v C C', groundLabelChosen Y P v C → groundLabelChosen Y P v C' → C = C')
    (e o : M) (ht : groundFiniteSequence t Z w) :
    ∃ B, groundLabelOutputs w A D R Y e o t B := by
  by_cases hex : ∃ P G, groundLabelArguments D R e o t P G
  · obtain ⟨P,G,hpe,hgo,hp,hg⟩ := hex
    obtain ⟨B,hB,hbd,hb⟩ := h.witnesses hy hu hp hg
    refine ⟨B,hB,hbd,?_⟩
    rintro Q V ⟨hqe,hvo,_⟩
    obtain ⟨i,_,ht⟩ := ht
    have hf : functionOn t i := ⟨Z,ht⟩
    obtain rfl := hf.single hpe hqe
    obtain rfl := hf.single hgo hvo
    exact hb
  · obtain ⟨b,hb,he⟩ := h.1.1.1.1
    exact ⟨b,embeds.subset (h.1.1.transitive _ hb),fun y hy => (he _ hy).elim,
      fun P G ha => (hex ⟨P,G,ha⟩).elim⟩

theorem groundLabelOrder.operation (h : groundLabelOrder w A d X D R)
    (hz : groundParameters D R Z) :
    ∃ F, groundOpSmall w Z F ∧ ∀ H, isSubset H Z → groundOpClosed w F H →
      ∀ E, isSubset E H → groundDenseFamily D R E → groundLabelClosedUnder w A d X D H E := by
  obtain ⟨Y,hy,hu⟩ := h.selector
  obtain ⟨e,hew,he⟩ := h.1.1.1.1
  obtain ⟨o,how,ho⟩ := h.1.1.1.2 e hew
  obtain ⟨T,hT,_⟩ := ground_sequences Z h.1.1
  obtain ⟨g,hg,hg'⟩ := ground_uniformize T
    (groundLabelOutputsF 0 1 2 3 4 5 6 7 8) ![w,A,D,R,Y,e,o] (by
      intro t ht
      simp only [realize_groundLabelOutputs]
      exact h.outputs hy hu e o ((hT t).mp ht))
  simp only [realize_groundLabelOutputs] at hg'
  obtain ⟨F,hf,hfe⟩ := groundOpSmall.of_formula h.1.1 Z
    (exQ (graphAtF 0 1 3 ⊓ belongsF 2 3)) ![g]
    (fun t y => ∃ B, graphAt g t B ∧ belongs y B) (fun _ _ => by
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs]
      rfl) (by
        intro t ht
        obtain ⟨B,hb,_⟩ := hg.entry ((hT _).mpr ht)
        obtain ⟨hbc,hbd,_⟩ := hg' _ _ hb
        refine ⟨B,hbc,?_⟩
        rintro y ⟨B',hb',hy⟩
        obtain rfl := hg.single hb hb'
        exact ⟨hz.1 _ (hbd y hy),hy⟩)
  refine ⟨F,hf,?_⟩
  intro H hh hcl E hsub hd P hph hp v hv
  obtain ⟨C,⟨hc,hcen⟩,_⟩ := hy P hp v hv
  refine ⟨C,hcen,?_⟩
  intro G hge s hs j hj
  have h0 : functionGraph e e H :=
    ⟨fun z hz => (he z hz).elim,fun z hz => (he z hz).elim⟩
  obtain ⟨a,ha,_,hap⟩ := ground_append_function ho h0 hph
  obtain ⟨k,t,hk,_,ht,hat,htg⟩ := groundFiniteSequence.append h.1.1 how ha (hsub _ hge)
  have hseq : groundFiniteSequence t H w := ⟨k,hk,ht⟩
  have ht' := hseq.widen hh
  obtain ⟨B,hb,_⟩ := hg.entry ((hT _).mpr ht')
  have harg : groundLabelArguments D R e o t P G := ⟨hap.mono hat,htg,hp,hd _ hge⟩
  obtain ⟨Q,hq⟩ := (hg' _ _ hb).2.2 _ _ harg _ hv _ hc _ hs _ hj
  exact ⟨Q,hq.1,hcl t hseq Q ((hfe t ht' Q).mpr ⟨B,hb,hq.2.1⟩),hq.2.2⟩

/-- The fusion master is witnessed by a single countably valued operation
on finite tuples, chosen before the small parameter set is specified. -/
theorem groundLabelOrder.proper (h : groundLabelOrder w A d X D R) : groundProper D R w := by
  obtain ⟨Z,hz,_⟩ := ground_parameters D R
  obtain ⟨F,hf,hop⟩ := h.operation hz
  refine ⟨Z,F,hz,hf,?_⟩
  intro H hh hsmall hcl P hp hph
  obtain ⟨E,hE⟩ := ground_separate H (groundDenseF 0 1 2) ![D,R]
  simp only [realize_groundDense] at hE
  have he : isSubset E H := fun G hg => ((hE G).mp hg).1
  have hd : groundDenseFamily D R E := fun G hg => ((hE G).mp hg).2
  obtain ⟨Q,hq,hm⟩ := (hop H hh hcl E he hd).master h
    (embeds.of_subset he hsmall) hp hph
  exact ⟨Q,hq,hm.on (fun _ h => h) fun G hG hg => (hE _).mpr ⟨hG,hg⟩⟩

end Michael.Internal
