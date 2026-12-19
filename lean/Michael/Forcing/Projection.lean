module

public import Michael.Forcing.External
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Projections induce complete embeddings

Given a surjective order-preserving map with exact lifting of stronger
conditions, preimages of regular lower sets are regular. The resulting
map between Boolean completions preserves arbitrary meets and joins.
-/

@[expose] public section

open Set Order

namespace Michael.Forcing

open Completion

universe u v w

/-- Exact lifting is convenient for restrictions of iterations. -/
structure Projection (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] where
  map : P → Q
  mono : Monotone map
  onto : Function.Surjective map
  lift : ∀ p q, q ≤ map p → ∃ r ≤ p, map r = q

namespace Projection

variable {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q] [Preorder R]

instance : CoeFun (Projection P Q) (fun _ => P → Q) := ⟨map⟩

variable (π : Projection P Q)

def comp (ρ : Projection Q R) : Projection P R where
  map := ρ ∘ π
  mono := ρ.mono.comp π.mono
  onto := ρ.onto.comp π.onto
  lift p r h := by
    obtain ⟨q, hq, hr⟩ := ρ.lift (π p) r h
    obtain ⟨s, hs, he⟩ := π.lift p q hq
    exact ⟨s, hs, (congrArg ρ.map he).trans hr⟩

def preimage (a : Completion Q) : LowerSet P :=
  ⟨π ⁻¹' (a.val : Set Q), fun _ _ h hp => a.val.lower (π.mono h) hp⟩

/-- Pull back a regular lower set. -/
noncomputable def pull (a : Completion Q) : Completion P :=
  Heyting.Regular.toRegular (π.preimage a)

theorem value_le_pull {p : P} {a : Completion Q} :
    value p ≤ π.pull a ↔ value (π p) ≤ a := by
  rw [value_le_iff_mem, pull, mem_regularization, le_iff_dense]
  constructor
  · intro h q hq
    obtain ⟨s, hs, he⟩ := π.lift p q hq
    obtain ⟨r, hr, hm⟩ := h s hs
    exact ⟨π r, (π.mono hr).trans_eq he, value_le_iff_mem.mpr hm⟩
  · intro h s hs
    obtain ⟨q, hq, hf⟩ := h (π s) (π.mono hs)
    obtain ⟨r, hr, he⟩ := π.lift s q hq
    exact ⟨r, hr, show π r ∈ a.val by rw [he]; exact value_le_iff_mem.mp hf⟩

theorem pull_val (a : Completion Q) : (π.pull a).val = π.preimage a := by
  apply SetLike.ext
  intro p
  exact value_le_iff_mem.symm.trans (π.value_le_pull.trans value_le_iff_mem)

theorem completion_ext {a b : Completion P} (h : ∀ p, value p ≤ a ↔ value p ≤ b) :
    a = b := by
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro p
  exact value_le_iff_mem.symm.trans ((h p).trans value_le_iff_mem)

theorem pull_injective : Function.Injective π.pull := by
  intro a b he
  apply completion_ext
  intro q
  obtain ⟨p, rfl⟩ := π.onto q
  rw [← π.value_le_pull, ← π.value_le_pull, he]

theorem pull_iInf {ι : Sort*} (f : ι → Completion Q) :
    π.pull (⨅ i, f i) = ⨅ i, π.pull (f i) := by
  apply completion_ext
  intro p
  simp only [value_le_pull, le_iInf_iff]

theorem pull_iSup {ι : Sort*} (f : ι → Completion Q) :
    π.pull (⨆ i, f i) = ⨆ i, π.pull (f i) := by
  apply completion_ext
  intro p
  rw [value_le_pull]
  change Forces _ _ ↔ Forces _ _
  rw [forces_iSup_iff, forces_iSup_iff]
  constructor
  · intro h s hs
    obtain ⟨q, hq, i, hi⟩ := h (π s) (π.mono hs)
    obtain ⟨r, hr, he⟩ := π.lift s q hq
    exact ⟨r, hr, i, π.value_le_pull.mpr (he.symm ▸ hi)⟩
  · intro h q hq
    obtain ⟨s, hs, he⟩ := π.lift p q hq
    obtain ⟨r, hr, i, hi⟩ := h s hs
    exact ⟨π r, (π.mono hr).trans_eq he, i, π.value_le_pull.mp hi⟩

/-- Complete embedding, in the form used by the transport lemmas. -/
noncomputable def embedding : CompleteLatticeHom (Completion Q) (Completion P) where
  toFun := π.pull
  map_sSup' s := by rw [sSup_image', sSup_eq_iSup' s, pull_iSup]
  map_sInf' s := by rw [sInf_image', sInf_eq_iInf' s, pull_iInf]

theorem embedding_injective : Function.Injective π.embedding := π.pull_injective

theorem forces_embedding_iff {p : P} {a : Completion Q} :
    Forces (value p) (π.embedding a) ↔ Forces (value (π p)) a := π.value_le_pull

theorem embedding_comp (ρ : Projection Q R) (a : Completion R) :
    (π.comp ρ).embedding a = π.embedding (ρ.embedding a) := by
  apply completion_ext
  intro p
  change Forces _ _ ↔ Forces _ _
  rw [forces_embedding_iff, forces_embedding_iff, forces_embedding_iff]
  rfl

/-- Push a filter forward by taking upward closure of the image. -/
def push (G : PFilter P) : PFilter Q :=
  (show Order.IsPFilter {q : Q | ∃ p ∈ G, π p ≤ q} from by
    apply Order.IsPFilter.of_def
    · obtain ⟨p, hp⟩ := G.nonempty
      exact ⟨π p, p, hp, le_rfl⟩
    · rintro _ ⟨p, hp, h⟩ _ ⟨p', hp', h'⟩
      obtain ⟨r, hr, hrp, hrp'⟩ := G.directed p hp p' hp'
      exact ⟨π r, ⟨r, hr, le_rfl⟩, (π.mono hrp).trans h, (π.mono hrp').trans h'⟩
    · rintro x y h ⟨p, hp, he⟩
      exact ⟨p, hp, he.trans h⟩).toPFilter

theorem mem_push {G : PFilter P} {q : Q} :
    q ∈ π.push G ↔ ∃ p ∈ G, π p ≤ q := Iff.rfl

theorem accept_push {G : PFilter P} {a : Completion Q} :
    External.Accept (π.push G) a ↔ External.Accept G (π.embedding a) := by
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨p, hp, he⟩ := π.mem_push.mp hq
    exact ⟨p, hp, π.value_le_pull.mpr ((value_mono he).trans ha)⟩
  · rintro ⟨p, hp, ha⟩
    exact ⟨π p, π.mem_push.mpr ⟨p, hp, le_rfl⟩, π.value_le_pull.mp ha⟩

theorem preimage_dense {D : Set Q} (h : External.Dense D) : External.Dense (π ⁻¹' D) := by
  intro p
  obtain ⟨q, hq, hqp⟩ := h (π p)
  obtain ⟨s, hs, he⟩ := π.lift p q hqp
  exact ⟨s, show π s ∈ D by rwa [he], hs⟩

theorem push_generic {G : PFilter P} {E : Set (Set Q)}
    (h : External.GenericFor G ((fun D => π ⁻¹' D) '' E)) :
    External.GenericFor (π.push G) E := by
  intro D hd hD
  obtain ⟨p, hp, hg⟩ := h _ (mem_image_of_mem _ hd) (π.preimage_dense hD)
  exact ⟨π p, hp, π.mem_push.mpr ⟨p, hg, le_rfl⟩⟩

end Projection

end Michael.Forcing
