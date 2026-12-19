module

public import Michael.Model.GroundSumPreservation
public import Michael.Forcing.GroundFinalContinuum
public import Michael.Forcing.GroundBitReindex
public import Michael.Forcing.GroundRealCapture

/-!
# Continuum bounds and the actual iterands of the internal sum iteration

The parameter controlling the bounds is properness of the whole order.
The bounds at proper prefixes allow one to discard the singleton case
in the specification of each step.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t T C w W K κ I β Q S b F H Z m U : M}

theorem groundSumIteration.stage (h : groundSumIteration w K κ C T P R t)
    (hβ : belongs β κ) (hf : groundPrefixStage P R T C w β Q S b F) :
    ∃ U H Z m Y i a, groundRestriction U T β ∧ graphAt T β a ∧ graphAt C β Y ∧
      groundIterandSpec groundSumStepF ![K] β U Q S b H Z m ∧
      groundRegularStage Q S H Z m K Y i a := by
  obtain ⟨a,ha,_⟩ := h.1.1.entry hβ
  obtain ⟨U,hU,Q',S',b',H,Z,m,Y,i,hQ,hS,hb,_,hY,hstep,hz⟩ := h.2.1 β a ha
  obtain rfl : Q' = Q := extensionality (fun x => (hQ x).trans (hf.histories x).symm)
  have hS' := hf.relation.restrictTables h.1.1 hU
  obtain rfl : S' = S := extensionality (fun x => (hS x).trans (hS' x).symm)
  obtain rfl : b' = b := (ground_blank β).unique hb hf.blank
  exact ⟨U,H,Z,m,Y,i,a,hU,ha,hY,hstep,hz⟩

theorem groundSumIteration.prefix_cover (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hβ : belongs β κ) (hf : groundPrefixStage P R T C w β Q S b F) :
    ∃ Y, groundBitCover Q S w Y ∧ embeds Y K := by
  obtain ⟨ht,he,hh,hr,_,ho⟩ := h
  obtain ⟨L,hl⟩ := ht.labels he
  exact hl.prefix_cover hs ht hh hr ho.preorder hp hβ hf

theorem groundSumIteration.prefix_continuum (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hβ : belongs β κ) (hf : groundPrefixStage P R T C w β Q S b F)
    {G : Set M} (hg : GroundGeneric Q S G) {D : hg.Extension hf.order.preorder}
    (hd : powerSet D (hg.embed hf.order w)) : embeds D (hg.embed hf.order K) := by
  obtain ⟨_,hy,hY⟩ := h.prefix_cover hs hp hβ hf
  exact hy.powerset hg hf.order hY hd

theorem groundSumIteration.actual_step (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hβ : belongs β κ) (hf : groundPrefixStage P R T C w β Q S b F)
    {G : Set M} (hg : GroundGeneric Q S G) (hz : groundRegularOrder Q S H Z m)
    (hstep : groundIterandSpec groundSumStepF ![K] β U Q S b H Z m) :
    groundSum (hg.embed hf.order w) (hg.interpret hf.order.preorder ⟨H,hz.1⟩)
      (hg.interpret hf.order.preorder ⟨Z,hz.2.1⟩)
      (hg.interpret hf.order.preorder ⟨m,hz.2.2.1⟩) := by
  let _ := hg.zfc hf.order
  obtain ⟨D,hd⟩ := ground_powerset (hg.embed hf.order w)
  exact (hg.sum_step hf.order hz hstep).2.2.2.actual (hg.embed_omega hf.order hs.omega) hd
    (h.prefix_continuum hs hp hβ hf hg hd)

theorem groundSumIteration.final_cover (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w) :
    ∃ Y, groundBitCover P R w Y ∧ embeds Y κ := by
  obtain ⟨ht,he,hh,hr,_,ho⟩ := h
  obtain ⟨L,hl⟩ := ht.labels he
  exact hl.final_cover hs ht hh hr ho.preorder hp

theorem groundSumIteration.final_continuum (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G)
    {D : hg.Extension ho.preorder} (hd : powerSet D (hg.embed ho w)) :
    embeds D (hg.embed ho κ) := by
  obtain ⟨_,hy,hY⟩ := h.final_cover hs hp
  exact hy.powerset hg ho hY hd

theorem groundSumIteration.baire_bound (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G)
    {D : hg.Extension ho.preorder} (hd : baireSpace D (hg.embed ho w)) :
    embeds D (hg.embed ho κ) := by
  let _ := hg.zfc ho
  obtain ⟨A,hA⟩ := ground_powerset (hg.embed ho w)
  have hf : groundFunctions D (hg.embed ho w) (hg.embed ho w) := hd
  exact (hf.countable_code (hg.embed_omega ho hs.omega) (embeds.refl _) (embeds.refl _) hA).trans
    (h.final_continuum hs hp ho hg hA)

end Michael.Internal
