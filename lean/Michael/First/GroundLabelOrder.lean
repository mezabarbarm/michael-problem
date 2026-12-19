module

public import Michael.Forcing.GroundInclusionOrder

public import Michael.First.GroundLabelRich

/-!
# The first internal order of closed rich families

Conditions are nonempty closed rich families of labellings, ordered by
inclusion. Restricting to a cylinder that meets the condition produces
a stronger condition. The internal coding bound uses only a comparison
of the power set of ω with the chosen index set.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelOrder (w A d X D R : M) : Prop :=
  groundLabelSpace w A d X ∧ groundLabelCarrier w A d X D ∧ groundInclusionOrder D R

def groundLabelOrderF (w A d X D R : Fin n) : Code n :=
  groundLabelSpaceF w A d X ⊓ (groundLabelCarrierF w A d X D ⊓ groundInclusionOrderF D R)

theorem realize_groundLabelOrder (w A d X D R : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelOrderF w A d X D R).Realize env vec ↔ groundLabelOrder (vec w) (vec A) (vec d)
      (vec X) (vec D) (vec R) := by
  simp only [groundLabelOrderF, groundLabelOrder, BoundedFormula.realize_inf,
    realize_groundLabelSpace, realize_groundLabelCarrier, realize_groundInclusionOrder]

variable {w A d X D R P Q K B κ I C s t : M}

theorem groundLabelSlice.subset (h : groundLabelSlice P s Q) : isSubset Q P :=
  fun y hy => ((h y).mp hy).1

theorem groundLabelSlice.nonempty (h : groundLabelSlice P s Q) (hs : groundLabelHits P s) :
    ∃ y, belongs y Q := by
  obtain ⟨y,hy,hsy⟩ := hs
  exact ⟨y,(h y).mpr ⟨hy,hsy⟩⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelRich.slice (h : groundLabelSpace w A d X)
    (hp : groundLabelRich w A d X P) (hpx : isSubset P X)
    (hs : groundFiniteSequence s w w) (hq : groundLabelSlice P s Q) :
    groundLabelRich w A d X Q := by
  rintro v hv hi t ht ⟨y,hy,hty⟩ E he
  obtain ⟨hyp,hsy⟩ := (hq y).mp hy
  rcases h.comparable hs ht (hpx y hyp) hsy hty with hst | hts
  · apply hp v hv hi t ht ⟨y,hyp,hty⟩ E
    intro z
    exact (he z).trans ⟨fun hz => ⟨hq.subset z hz.1,hz.2⟩,fun hz =>
      ⟨(hq z).mpr ⟨hz.1,fun a ha => hz.2 a (hst a ha)⟩,hz.2⟩⟩
  · apply hp v hv hi s hs ⟨y,hyp,hsy⟩ E
    intro z
    exact (he z).trans ⟨fun hz => (hq z).mp hz.1,fun hz =>
      ⟨(hq z).mpr hz,fun a ha => hz.2 a (hts a ha)⟩⟩

theorem groundLabelCondition.slice (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hs : groundFiniteSequence s w w)
    (hhit : groundLabelHits P s) (hq : groundLabelSlice P s Q) :
    groundLabelCondition w A d X Q :=
  ⟨hp.1.slice h.1 h.labels hs hq,hq.nonempty hhit,hp.2.2.slice h hp.1.1 hs hq⟩

/-- The carrier is a subset of the internal power set of the labelling space. -/
theorem ground_label_carrier (w A d X : M) : ∃! D, groundLabelCarrier w A d X D := by
  obtain ⟨B,hB⟩ := ground_powerset X
  obtain ⟨D,hD⟩ := ground_separate B (groundLabelConditionF 0 1 2 3 4) ![w,A,d,X]
  have hd : groundLabelCarrier w A d X D := by
    intro P
    simp only [hD,realize_groundLabelCondition]
    exact ⟨And.right,fun hp => ⟨(hB P).mpr hp.1.1,hp⟩⟩
  exact ⟨D,hd,fun E he => extensionality fun P => (he P).trans (hd P).symm⟩

theorem groundLabelOrder.order (h : groundLabelOrder w A d X D R) : forcingOrder D R X :=
  h.2.2.order ((h.2.1 X).mpr h.1.full) fun P hp => ((h.2.1 P).mp hp).1.1

theorem groundLabelOrder.refine (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (hs : groundFiniteSequence s w w) (hhit : groundLabelHits P s) :
    ∃ Q, graphAt R Q P ∧ groundLabelSlice P s Q := by
  obtain ⟨Q,hq,_⟩ := ground_label_slice P s
  have hc := ((h.2.1 P).mp hp).slice h.1 hs hhit hq
  exact ⟨Q,(h.2.2.at_iff Q P).mpr ⟨(h.2.1 Q).mpr hc,hp,hq.subset⟩,hq⟩

/-- Every prescribed internal finite level can be decided below a condition. -/
theorem groundLabelOrder.decide (h : groundLabelOrder w A d X D R) (hp : belongs P D)
    {m : M} (hm : belongs m w) :
    ∃ Q s, graphAt R Q P ∧ functionGraph s m w ∧ ∀ y, belongs y Q → isSubset s y := by
  obtain ⟨hc,⟨x,hx⟩,_⟩ := (h.2.1 P).mp hp
  have hf := h.1.label (hc.1 x hx)
  obtain ⟨s,hs,hsub⟩ := ground_graph_restrict x m w (fun j hj => by
    obtain ⟨z,hz,hx,_⟩ := hf.2 j (h.1.1.transitive m hm j hj)
    exact ⟨z,hz,hx⟩) (fun j hj _ _ => hf.single (h.1.1.transitive m hm j hj))
  obtain ⟨Q,hqp,hq⟩ := h.refine hp ⟨m,hm,hs⟩ ⟨x,hx,hsub⟩
  exact ⟨Q,s,hqp,hs,fun y hy => ((hq y).mp hy).2⟩

theorem groundLabelOrder.small (h : groundLabelOrder w A d X D R)
    (hb : powerSet B w) (hk : embeds B K) : embeds D K := by
  obtain ⟨L,hL,_⟩ := ground_sequences w h.1.1
  obtain ⟨V,hV⟩ := ground_powerset L
  exact (ground_label_codes h.1.1 hL hV (fun p hp => ((h.2.1 p).mp hp).1)).trans
    (((hL.countable h.1.1 (embeds.refl w)).powersets hV hb).trans hk)

theorem ground_label_order (hw : omegaSet w) :
    ∃ A d X D R, groundLabelOrder w A d X D R ∧ forcingOrder D R X := by
  obtain ⟨A,d,X,h⟩ := ground_label_space hw
  obtain ⟨D,hd,_⟩ := ground_label_carrier w A d X
  obtain ⟨R,hr,_⟩ := ground_inclusion_order D
  have ho : groundLabelOrder w A d X D R := ⟨h,hd,hr⟩
  exact ⟨A,d,X,D,R,ho,ho.order⟩

omit [M ⊨ ZFC.theory] in
theorem ground_ch_label_order (hz : M ⊨ zfcCH) :
    ∃ w B K κ I C A d X D R : M, groundIndexSystem w B K κ I C ∧
      groundLabelOrder w A d X D R ∧ forcingOrder D R X ∧ embeds D K := by
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hz).1
  obtain ⟨w,B,K,κ,I,C,h⟩ := ground_ch_index_system hz
  obtain ⟨A,d,X,D,R,ho,hr⟩ := ground_label_order h.omega
  exact ⟨w,B,K,κ,I,C,A,d,X,D,R,h,ho,hr,ho.small h.powers h.intoFirst⟩

end Michael.Internal
