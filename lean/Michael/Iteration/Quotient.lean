module

public import Michael.Forcing.DenseEmbedding
public import Michael.Forcing.InternalFilter

/-!
# Factorization by a complete projection

The quotient over an external filter inherits the original order. A
specific ground dense test suffices to transfer density to that quotient.
The Boolean name for the quotient is built using the projected conditions.
-/

@[expose] public section

open Set Order BooleanValued BooleanValued.BVSet

namespace Michael.Forcing.Projection

open Completion External

universe u v

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (π : Projection P Q)

abbrev Fiber (G : PFilter Q) := {p : P // π p ∈ G}

/-- Ground test transferring one dense set to one condition of the quotient. -/
def fiberTest (p : P) (D : Set P) : Set Q :=
  {q | ¬ Compatible q (π p) ∨ ∃ d ∈ D, d ≤ p ∧ π d = q}

theorem dense_fiberTest (p : P) {D : Set P} (hd : Dense D) : Dense (π.fiberTest p D) := by
  intro q
  by_cases hc : Compatible q (π p)
  · obtain ⟨s, hsq, hsp⟩ := hc
    obtain ⟨r, hr, he⟩ := π.lift p s hsp
    obtain ⟨d, hd', hdr⟩ := hd r
    exact ⟨π d, Or.inr ⟨d, hd', hdr.trans hr, rfl⟩, (π.mono hdr).trans (he.le.trans hsq)⟩
  · exact ⟨q, Or.inl hc, le_rfl⟩

theorem fiber_dense {G : PFilter Q} {sets : Set (Set Q)} (hg : GenericFor G sets)
    {D : Set P} (hd : Dense D) (ht : ∀ p, π.fiberTest p D ∈ sets) :
    Dense {p : π.Fiber G | p.val ∈ D} := by
  intro p
  obtain ⟨q, hq, hqg⟩ := hg _ (ht p.val) (π.dense_fiberTest p.val hd)
  rcases hq with hn | ⟨d, hd', hdp, rfl⟩
  · obtain ⟨s, _, hsq, hsp⟩ := G.directed q hqg (π p.val) p.property
    exact (hn ⟨s, hsq, hsp⟩).elim
  · exact ⟨⟨d, hqg⟩, hd', hdp⟩

theorem fiber_dense_below {G : PFilter Q} {q : Q} (hq : q ∈ G) :
    Dense {p : π.Fiber G | π p.val ≤ q} := by
  intro p
  obtain ⟨s, hs, hsq, hsp⟩ := G.directed q hq _ p.property
  obtain ⟨r, hr, he⟩ := π.lift p.val s hsp
  exact ⟨⟨r, he.symm ▸ hs⟩, he.le.trans hsq, hr⟩

/-- Given a filter in a quotient, take its image in the full order. -/
def assemble {G : PFilter Q} (H : PFilter (π.Fiber G)) : PFilter P :=
  (show IsPFilter (Subtype.val '' (H : Set (π.Fiber G))) from by
    apply IsPFilter.of_def
    · exact H.nonempty.image _
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hrp, hrq⟩ := H.directed p hp q hq
      exact ⟨r.val, ⟨r, hr, rfl⟩, hrp, hrq⟩
    · rintro _ y h ⟨p, hp, rfl⟩
      exact ⟨⟨y, PFilter.mem_of_le (π.mono h) p.property⟩, PFilter.mem_of_le h hp, rfl⟩).toPFilter

theorem mem_assemble {G : PFilter Q} {H : PFilter (π.Fiber G)} {p : P} :
    p ∈ π.assemble H ↔ ∃ q ∈ H, q.val = p := Iff.rfl

theorem assembled_generic {G : PFilter Q} {H : PFilter (π.Fiber G)}
    {E : Set (Set P)} {sets : Set (Set Q)} (hg : GenericFor G sets)
    (ht : ∀ D ∈ E, ∀ p, π.fiberTest p D ∈ sets)
    (hh : GenericFor H ((fun D => {p : π.Fiber G | p.val ∈ D}) '' E)) :
    GenericFor (π.assemble H) E := by
  intro D hd hD
  obtain ⟨p, hp, hph⟩ := hh _ (mem_image_of_mem _ hd) (π.fiber_dense hg hD (ht D hd))
  exact ⟨p.val, hp, π.mem_assemble.mpr ⟨p, hph, rfl⟩⟩

theorem push_assemble {G : PFilter Q} {H : PFilter (π.Fiber G)}
    (h : ∀ q ∈ G, Meets H {p : π.Fiber G | π p.val ≤ q}) :
    π.push (π.assemble H) = G := by
  apply SetLike.ext
  intro q
  rw [mem_push]
  constructor
  · rintro ⟨p, hp, hpq⟩
    obtain ⟨s, _, rfl⟩ := π.mem_assemble.mp hp
    exact PFilter.mem_of_le hpq s.property
  · intro hq
    obtain ⟨p, hp, hph⟩ := h q hq
    exact ⟨p.val, π.mem_assemble.mpr ⟨p, hph, rfl⟩, hp⟩

section Names

variable {X Y : Type u} [Preorder X] [Preorder Y] (ρ : Projection X Y)

/-- Ground carrier with all elements checked. -/
noncomputable def fullCarrier (X Y : Type u) [Preorder X] [Preorder Y] :
    BVSet.{u,u} (Completion Y) := check (family (Set.univ : Set X))

/-- Checked conditions weighted by membership of their projections in
the prefix generic. -/
noncomputable def fiberName : BVSet.{u,u} (Completion Y) :=
  BVSet.mk X (fun p => check (code p)) (fun p => value (ρ p))

theorem mem_fiberName (p : X) :
    (check (code p) ∈ᴮ ρ.fiberName) = value (ρ p) := by
  rw [fiberName, mem_mk]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases he : p = q
    · subst q
      exact inf_le_left
    rw [check_bvEq_bot_of_not_equiv (fun h => he (code_injective h)), inf_bot_eq]
    exact bot_le
  · apply le_iSup_of_le p
    rw [bvEq_refl, inf_top_eq]

theorem mem_fullCarrier (p : X) :
    (check (code p) ∈ᴮ fullCarrier X Y) = ⊤ := by
  apply check_mem_top_of_mem
  exact PSet.Mem.mk _ (⟨p, mem_univ p⟩ : (Set.univ : Set X))

theorem fiber_subset (x : BVSet.{u,u} (Completion Y)) :
    (x ∈ᴮ ρ.fiberName) ≤ (x ∈ᴮ fullCarrier X Y) := by
  simp only [fiberName, fullCarrier, family, check_mk, mem_mk, top_inf_eq]
  exact iSup_le fun p => le_iSup_of_le (⟨p, mem_univ p⟩ : (Set.univ : Set X)) inf_le_right

end Names

end Michael.Forcing.Projection
