module

public import Michael.Forcing.Projection

/-! Boolean completions of densely equivalent preorders. -/

@[expose] public section

open Set

namespace Michael.Forcing

open Completion

universe u v

/-- Order reflection and density suffice; injectivity of presentations
is unnecessary for a preorder. -/
structure DenseEmbedding (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] where
  map : P → Q
  le_iff : ∀ {p q}, map p ≤ map q ↔ p ≤ q
  dense : ∀ q, ∃ p, map p ≤ q

namespace DenseEmbedding

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

instance : CoeFun (DenseEmbedding P Q) (fun _ => P → Q) := ⟨map⟩

variable (e : DenseEmbedding P Q)

theorem mono : Monotone e := fun _ _ h => e.le_iff.mpr h

theorem compatible_iff (p q : P) : Compatible (e p) (e q) ↔ Compatible p q := by
  constructor
  · rintro ⟨r,hrp,hrq⟩
    obtain ⟨s,hs⟩ := e.dense r
    exact ⟨s,e.le_iff.mp (hs.trans hrp),e.le_iff.mp (hs.trans hrq)⟩
  · rintro ⟨r,hrp,hrq⟩
    exact ⟨e r,e.mono hrp,e.mono hrq⟩

def preimage (a : Completion Q) : LowerSet P :=
  ⟨e ⁻¹' (a.val : Set Q), fun _ _ h hp => a.val.lower (e.mono h) hp⟩

noncomputable def pull (a : Completion Q) : Completion P :=
  Heyting.Regular.toRegular (e.preimage a)

theorem value_le_pull {p : P} {a : Completion Q} :
    value p ≤ e.pull a ↔ value (e p) ≤ a := by
  rw [value_le_iff_mem, pull, mem_regularization, le_iff_dense]
  constructor
  · intro h q hq
    obtain ⟨s,hs⟩ := e.dense q
    obtain ⟨r,hr,hm⟩ := h s (e.le_iff.mp (hs.trans hq))
    exact ⟨e r,(e.mono hr).trans hs,value_le_iff_mem.mpr hm⟩
  · intro h s hs
    obtain ⟨q,hq,hm⟩ := h (e s) (e.mono hs)
    obtain ⟨r,hr⟩ := e.dense q
    exact ⟨r,e.le_iff.mp (hr.trans hq),
      value_le_iff_mem.mp ((value_mono hr).trans hm)⟩

theorem pull_mono : Monotone e.pull := by
  intro a b hab p hp
  exact value_le_iff_mem.mp (e.value_le_pull.mpr
    ((e.value_le_pull.mp (value_le_iff_mem.mpr hp)).trans hab))

theorem pull_reflects {a b : Completion Q} (h : e.pull a ≤ e.pull b) : a ≤ b := by
  intro q hq
  apply value_le_iff_mem.mp
  apply le_iff_dense.mpr
  intro r hr
  obtain ⟨p,hp⟩ := e.dense r
  have hpa : value (e p) ≤ a :=
    (value_mono (hp.trans hr)).trans (value_le_iff_mem.mpr hq)
  exact ⟨e p,hp,e.value_le_pull.mp ((e.value_le_pull.mpr hpa).trans h)⟩

theorem pull_le_iff {a b : Completion Q} : e.pull a ≤ e.pull b ↔ a ≤ b :=
  ⟨e.pull_reflects,fun h => e.pull_mono h⟩

theorem pull_injective : Function.Injective e.pull :=
  fun _ _ h => le_antisymm (e.pull_reflects h.le) (e.pull_reflects h.ge)

theorem pull_iInf {ι : Sort*} (f : ι → Completion Q) :
    e.pull (⨅ i, f i) = ⨅ i, e.pull (f i) := by
  apply Projection.completion_ext
  intro p
  simp only [value_le_pull, le_iInf_iff]

theorem pull_iSup {ι : Sort*} (f : ι → Completion Q) :
    e.pull (⨆ i, f i) = ⨆ i, e.pull (f i) := by
  apply Projection.completion_ext
  intro p
  rw [value_le_pull]
  change Forces _ _ ↔ Forces _ _
  rw [forces_iSup_iff,forces_iSup_iff]
  constructor
  · intro h s hs
    obtain ⟨q,hq,i,hi⟩ := h (e s) (e.mono hs)
    obtain ⟨r,hr⟩ := e.dense q
    exact ⟨r,e.le_iff.mp (hr.trans hq),i,
      e.value_le_pull.mpr ((value_mono hr).trans hi)⟩
  · intro h q hq
    obtain ⟨s,hs⟩ := e.dense q
    obtain ⟨r,hr,i,hi⟩ := h s (e.le_iff.mp (hs.trans hq))
    exact ⟨e r,(e.mono hr).trans hs,i,e.value_le_pull.mp hi⟩

theorem pull_value (p : P) : e.pull (value (e p)) = value p := by
  apply Projection.completion_ext
  intro q
  rw [value_le_pull,value_le_value,value_le_value]
  constructor
  · intro h r hr
    exact (e.compatible_iff r p).mp (h (e r) (e.mono hr))
  · intro h r hr
    obtain ⟨s,hs⟩ := e.dense r
    obtain ⟨t,hts,htp⟩ := h s (e.le_iff.mp (hs.trans hr))
    exact ⟨e t,(e.mono hts).trans hs,e.mono htp⟩

theorem pull_surjective : Function.Surjective e.pull := by
  intro a
  refine ⟨⨆ p : P, ⨆ _ : value p ≤ a, value (e p), ?_⟩
  simp only [pull_iSup,pull_value]
  refine le_antisymm (iSup_le fun p => iSup_le fun hp => hp) ?_
  intro p hp
  exact value_le_iff_mem.mp (le_iSup_of_le p
    (le_iSup_of_le (value_le_iff_mem.mpr hp) le_rfl))

/-- The completion map used for transporting Boolean names and values. -/
noncomputable def hom : CompleteLatticeHom (Completion Q) (Completion P) where
  toFun := e.pull
  map_sSup' s := by rw [sSup_image',sSup_eq_iSup' s,pull_iSup]
  map_sInf' s := by rw [sInf_image',sInf_eq_iInf' s,pull_iInf]

noncomputable def equivalence : Completion Q ≃o Completion P where
  toEquiv := Equiv.ofBijective e.pull ⟨e.pull_injective,e.pull_surjective⟩
  map_rel_iff' := e.pull_le_iff

theorem hom_value (p : P) : e.hom (value (e p)) = value p := e.pull_value p

end DenseEmbedding
end Michael.Forcing
