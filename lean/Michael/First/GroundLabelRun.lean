module

public import Michael.First.GroundLabelApproach

/-!
# Internal fusion states and simultaneous choices of children

A state records a condition, the test to preserve and its depth. Each
row records a terminal family and a child for each natural number. A
single enumeration of all block and test pairs supplies the requests.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelTag (x P v i : M) : Prop :=
  ∃ z, pairCode z v i ∧ pairCode x P z

def groundLabelTagF (x P v i : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) v.castSucc i.castSucc ⊓ pairCodeF x.castSucc P.castSucc (Fin.last
    n))

theorem realize_groundLabelTag (x P v i : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTagF x P v i).Realize env vec ↔ groundLabelTag (vec x) (vec P) (vec v) (vec i) :=
      by
  simp only [groundLabelTagF, groundLabelTag, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelNext (J D H G P C k j y : M) : Prop :=
  ∃ s t Q, atomLookup J j s t ∧ groundLabelTag y Q t k ∧ groundLabelRefinement D H G P C s j Q

def groundLabelNextF (J D H G P C k j y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (exQ (atomLookupF (l3 J) (l3 j) (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc ⊓ (groundLabelTagF (l3 y) (Fin.last (n+2)) (Fin.last (n+1)).castSucc (l3 k) ⊓
    groundLabelRefinementF (l3 D) (l3 H) (l3 G) (l3 P) (l3 C) (Fin.last n).castSucc.castSucc (l3
    j) (Fin.last (n+2))))))

theorem realize_groundLabelNext (J D H G P C k j y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelNextF J D H G P C k j y).Realize env vec ↔ groundLabelNext (vec J) (vec D) (vec H)
      (vec G) (vec P) (vec C) (vec k) (vec j) (vec y) := by
  simp only [groundLabelNextF, groundLabelNext, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_atomLookup, realize_groundLabelTag,
    realize_groundLabelRefinement, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRow (w A d X D H S J L x b : M) : Prop :=
  ∃ P v i, groundLabelTag x P v i ∧ ∃ G k, graphAt L i G ∧ isSuccessor i k ∧ ∃ C f, pairCode b C f
    ∧ groundLabelCenter w A d X v P C ∧ functionGraph f w S ∧ ∀ j y, graphAt f j y →
    groundLabelNext J D H G P C k j y

def groundLabelRowF (w A d X D H S J L x b : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l8 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l9 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (groundLabelTagF (l3 x) (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc
    (Fin.last (n+2)) ⊓ exQ (exQ (graphAtF (l5 L) (Fin.last (n+2)).castSucc.castSucc (Fin.last
    (n+3)).castSucc ⊓ (isSuccessorF (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+4)) ⊓ exQ (exQ
    (pairCodeF (l7 b) (Fin.last (n+5)).castSucc (Fin.last (n+6)) ⊓ (groundLabelCenterF (l7 w) (l7
    A) (l7 d) (l7 X) (l5 (Fin.last (n+1))) (l6 (Fin.last n)) (Fin.last (n+5)).castSucc ⊓
    (functionGraphF (Fin.last (n+6)) (l7 w) (l7 S) ⊓ allQ (allQ (impQ (graphAtF (Fin.last
    (n+6)).castSucc.castSucc (Fin.last (n+7)).castSucc (Fin.last (n+8))) (groundLabelNextF (l9 J)
    (l9 D) (l9 H) (l5 (Fin.last (n+3))) (l8 (Fin.last n)) (l3 (Fin.last (n+5))) (l4 (Fin.last
    (n+4))) (Fin.last (n+7)).castSucc (Fin.last (n+8)))))))))))))))

theorem realize_groundLabelRow (w A d X D H S J L x b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRowF w A d X D H S J L x b).Realize env vec ↔ groundLabelRow (vec w) (vec A) (vec
      d) (vec X) (vec D) (vec H) (vec S) (vec J) (vec L) (vec x) (vec b) := by
  simp only [groundLabelRowF, groundLabelRow, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_groundLabelTag, realize_graphAt, realize_isSuccessor, realize_pairCode,
    realize_groundLabelCenter, realize_functionGraph, realize_groundLabelNext, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelStates (w A D H S : M) : Prop :=
  ∀ x, belongs x S ↔ ∃ P v i, groundLabelTag x P v i ∧ belongs P D ∧ belongs P H ∧
    groundLabelRequest w A v ∧ belongs i w

def groundLabelSchedule (w A J : M) : Prop :=
  functionOn J w ∧
    (∀ j, belongs j w → ∃ s v, atomLookup J j s v ∧
      groundFiniteSequence s w w ∧ groundLabelRequest w A v) ∧
    ∀ s v, groundFiniteSequence s w w → groundLabelRequest w A v → ∃ j, atomLookup J j s v

structure groundLabelRun (w A d X D H E S J L F : M) : Prop where
  space : groundLabelSpace w A d X
  carrier : groundLabelCarrier w A d X D
  states : groundLabelStates w A D H S
  schedule : groundLabelSchedule w A J
  dense : surjectiveGraph L w E
  rows : functionOn F S
  chosen : ∀ x b, graphAt F x b → groundLabelRow w A d X D H S J L x b

variable {w A d X D R H E S J L F C P Q V G v j k s t x y f b i : M}

variable [M ⊨ ZFC.theory]

theorem ground_label_tag (P v i : M) : ∃ x, groundLabelTag x P v i := by
  obtain ⟨z,hz⟩ := pairCode_exists v i
  obtain ⟨x,hx⟩ := pairCode_exists P z
  exact ⟨x,z,hz,hx⟩

theorem groundLabelTag.inj (hx : groundLabelTag x P v i)
    (hy : groundLabelTag x Q t j) : P = Q ∧ v = t ∧ i = j := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  obtain ⟨rfl,rfl⟩ := hx.inj hy
  exact ⟨rfl,ha.inj hb⟩

theorem functionOn.atom_single (hf : functionOn F S)
    (h : atomLookup F x P v) (h' : atomLookup F x Q t) : P = Q ∧ v = t := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := h'
  obtain rfl := hf.single hx hy
  exact ha.inj hb

theorem ground_label_parts (hw : omegaSet w) (A : M) :
    ∃ V, ∀ v, belongs v V ↔ groundLabelRequest w A v := by
  obtain ⟨T,hT,_⟩ := ground_sequences A hw
  obtain ⟨V,hV⟩ := ground_separate T (groundLabelIndependentF 0) (default : Fin 0 → M)
  refine ⟨V,fun v => ?_⟩
  simp only [hV,hT v,realize_groundLabelIndependent]
  rfl

theorem ground_label_states (hw : omegaSet w) (A D H : M) :
    ∃ S, groundLabelStates w A D H S := by
  obtain ⟨V,hV⟩ := ground_label_parts hw A
  obtain ⟨B,hB,_⟩ := ground_product V w
  obtain ⟨U,hU,_⟩ := ground_intersection_set D H
  obtain ⟨S,hS,_⟩ := ground_product U B
  refine ⟨S,fun x => (hS x).trans ?_⟩
  constructor
  · rintro ⟨P,hp,z,hz,hx⟩
    obtain ⟨v,hv,i,hi,hz⟩ := (hB z).mp hz
    exact ⟨P,v,i,⟨z,hz,hx⟩,((hU P).mp hp).1,((hU P).mp hp).2,(hV v).mp hv,hi⟩
  · rintro ⟨P,v,i,⟨z,hz,hx⟩,hp,hp',hv,hi⟩
    exact ⟨P,(hU P).mpr ⟨hp,hp'⟩,z,(hB z).mpr ⟨v,(hV v).mpr hv,i,hi,hz⟩,hx⟩

theorem ground_label_schedule (h : groundLabelSpace w A d X) :
    ∃ J, groundLabelSchedule w A J := by
  obtain ⟨V,hV⟩ := ground_label_parts h.1 A
  obtain ⟨T,hT,_⟩ := ground_sequences A h.1
  obtain ⟨B,hB,_⟩ := ground_sequences w h.1
  obtain ⟨U,hU,_⟩ := ground_product B V
  obtain ⟨W,hW,_⟩ := ground_product w w
  have hv : embeds V w := embeds.of_subset
    (fun v hmem => (hT v).mpr ((hV v).mp hmem).1) (hT.countable h.1 ⟨d,h.index⟩)
  have hu := (hU.embeds hW (hB.countable h.1 (embeds.refl w)) hv).trans
    (embeds_pairs_omega h.1 (fun p hp => (hW p).mp hp))
  obtain ⟨e,_,he⟩ := h.1.1.1
  obtain ⟨z,hz⟩ := pairCode_exists e e
  obtain ⟨J,hJ⟩ := hu.surjection ((hU z).mpr
    ⟨e,hB.empty h.1 he,e,(hV e).mpr (.empty h.1 he),hz⟩)
  refine ⟨J,⟨U,hJ.1⟩,?_,?_⟩
  · intro j hj
    obtain ⟨q,hq,hjq,_⟩ := hJ.1.2 j hj
    obtain ⟨s,hs,v,hv,hq⟩ := (hU q).mp hq
    exact ⟨s,v,⟨q,hq,hjq⟩,(hB _).mp hs,(hV _).mp hv⟩
  · intro s v hs hv
    obtain ⟨q,hq⟩ := pairCode_exists s v
    obtain ⟨j,_,hj⟩ := hJ.2 q ((hU _).mpr ⟨s,(hB _).mpr hs,v,(hV _).mpr hv,hq⟩)
    exact ⟨j,q,hq,hj⟩

theorem groundLabelStates.info (hs : groundLabelStates w A D H S) (hx : belongs x S)
    (ht : groundLabelTag x P v i) :
    belongs P D ∧ belongs P H ∧ groundLabelRequest w A v ∧ belongs i w := by
  obtain ⟨_,_,_,ht',hp⟩ := (hs _).mp hx
  obtain ⟨rfl,rfl,rfl⟩ := ht.inj ht'
  exact hp

theorem groundLabelClosedUnder.row (hw : omegaSet w)
    (hc : groundLabelClosedUnder w A d X D H E) (hs : groundLabelStates w A D H S)
    (hj : groundLabelSchedule w A J) (hl : surjectiveGraph L w E) (hx : belongs x S) :
    ∃ b, groundLabelRow w A d X D H S J L x b := by
  obtain ⟨P,v,i,ht,hp,hph,hv,hi⟩ := (hs _).mp hx
  obtain ⟨G,hg,hig,_⟩ := hl.1.2 i hi
  obtain ⟨k,hk,hik⟩ := hw.1.2 i hi
  obtain ⟨C,hC,ha⟩ := hc P hph hp v hv
  obtain ⟨f,hf,he⟩ := ground_uniformize w
    (groundLabelNextF 0 1 2 3 4 5 6 7 8) ![J,D,H,G,P,C,k] (by
      intro j hjw
      simp only [realize_groundLabelNext]
      obtain ⟨s,t,hj',hs',ht'⟩ := hj.2.1 j hjw
      obtain ⟨Q,hq⟩ := ha G hg s hs' j hjw
      obtain ⟨y,hy⟩ := ground_label_tag Q t k
      exact ⟨y,s,t,Q,hj',hy,hq⟩)
  simp only [realize_groundLabelNext] at he
  obtain ⟨b,hb⟩ := pairCode_exists C f
  refine ⟨b,P,v,i,ht,G,k,hig,hik,C,f,hb,hC,hf.bounded_by ?_,he⟩
  intro j y hy
  obtain ⟨s,t,Q,hst,hy',hq⟩ := he j y hy
  obtain ⟨_,_,hj',_,ht'⟩ := hj.2.1 j (hf.domain hy)
  obtain ⟨rfl,rfl⟩ := hj.1.atom_single hst hj'
  exact (hs y).mpr ⟨Q,t,k,hy',hq.1,hq.2.1,ht',hk⟩

theorem groundLabelClosedUnder.run (h : groundLabelOrder w A d X D R)
    (hc : groundLabelClosedUnder w A d X D H E) (he : embeds E w) (hg : belongs G E) :
    ∃ S J L F, groundLabelRun w A d X D H E S J L F := by
  obtain ⟨S,hs⟩ := ground_label_states h.1.1 A D H
  obtain ⟨J,hj⟩ := ground_label_schedule h.1
  obtain ⟨L,hl⟩ := he.surjection hg
  obtain ⟨F,hF,hf⟩ := ground_uniformize S
    (groundLabelRowF 0 1 2 3 4 5 6 7 8 9 10) ![w,A,d,X,D,H,S,J,L] (by
      intro x hx
      simp only [realize_groundLabelRow]
      exact hc.row h.1.1 hs hj hl hx)
  simp only [realize_groundLabelRow] at hf
  exact ⟨S,J,L,F,h.1,h.2.1,hs,hj,hl,hF,hf⟩

end Michael.Internal
