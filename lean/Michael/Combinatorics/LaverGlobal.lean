module

public import Michael.Combinatorics.LaverBoolean

/-!
# Global Boolean values of finite prefixes and eventual row tests

The generic sequence is described by a partition of the unit at each
finite level. No branch belonging to the ground universe is substituted
for the generic sequence. All joins over ground functions are explicit.
-/

@[expose] public section

open Set
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry}

/-- Boolean value that the generic stem sequence starts with the rows of
`t`, in reverse list order. -/
noncomputable def hit (t : Node) : Completion (Laver U) :=
  ⨆ P : {P : Laver U // t <:+ P.stem}, value P.val

theorem hit_of_suffix {P : Laver U} {t : Node} (h : t <:+ P.stem) :
    value P ≤ hit t := le_iSup (fun Q : {Q : Laver U // t <:+ Q.stem} => value Q.val) ⟨P, h⟩

theorem hit_mono {s t : Node} (h : s <:+ t) :
    hit (U := U) t ≤ hit s :=
  iSup_le fun P => hit_of_suffix (h.trans P.property)

/-- A conditional assertion on a finite prefix follows from checking it
on every stronger condition with that prefix already in its stem. -/
theorem force_hit (P : Laver U) (t : Node) (a : Completion (Laver U))
    (h : ∀ S ≤ P, t <:+ S.stem → value S ≤ a) :
    value P ≤ hit t ⇨ a := by
  apply le_himp_iff.mpr
  intro S hs
  have hle : value S ≤ value P ⊓ hit t := value_le_iff_mem.mpr hs
  apply value_le_iff_mem.mp
  apply le_iff_dense.mpr
  intro V hv
  obtain ⟨T, ht, hp⟩ := value_le_value.mp (hle.trans inf_le_left) V hv
  have ht' : Forces (value T) (hit t) :=
    (value_mono (ht.trans hv)).trans (hle.trans inf_le_right)
  obtain ⟨Z, hz, W, hw⟩ := (forces_iSup_iff (f := fun W : {W : Laver U // t <:+ W.stem} =>
    value W.val)).mp ht' T le_rfl
  obtain ⟨Y, hy, hYW⟩ := value_le_value.mp hw Z le_rfl
  exact ⟨Y, hy.trans (hz.trans ht),
    h Y (hy.trans (hz.trans hp)) (W.property.trans (stem_suffix hYW))⟩

theorem hit_disjoint {s t : Node} (hlen : s.length = t.length) (hne : s ≠ t) :
    Disjoint (hit (U := U) s) (hit t) := by
  apply disjoint_iff_inf_le.mpr
  apply le_himp_iff.mp
  apply iSup_le
  intro P
  apply force_hit
  intro Q hQ ht
  have hs := P.property.trans (stem_suffix hQ)
  exact (hne ((List.suffix_of_suffix_length_le hs ht hlen.le).eq_of_length hlen)).elim

theorem hit_level (U : Ultrafilter Entry) (n : ℕ) :
    (⨆ t : {t : Node // t.length = n}, hit (U := U) t.val) = ⊤ := by
  apply Completion.eq_top_iff.mpr
  intro P
  apply le_iff_dense.mpr
  intro Q hq
  obtain ⟨s, hs, hn⟩ := long_node Q n
  let t := s.drop (s.length - n)
  have ht : t.length = n := by simp only [t, List.length_drop]; omega
  exact ⟨Q.below s hs, below_le hs, le_iSup_of_le (⟨t, ht⟩ : {t : Node // t.length = n})
    (hit_of_suffix (List.drop_suffix _ _))⟩

/-- The Boolean assertion that all rows after some cutoff satisfy the
given test. The outer join chooses a natural cutoff, the meets quantify
over all possible finite histories and their next row. -/
noncomputable def eventualRows
    (test : Node → Entry → Completion (Laver U)) : Completion (Laver U) :=
  ⨆ N : ℕ, ⨅ s : Node, ⨅ _ : N ≤ s.length, ⨅ e : Entry, hit (e :: s) ⇨ test s e

theorem force_eventual (P : Laver U) (test : Node → Entry → Completion (Laver U))
    (h : ∀ s ∈ P.nodes, ∀ e (he : e :: s ∈ P.nodes),
      Forces (value (P.below _ he)) (test s e)) :
    Forces (value P) (eventualRows test) := by
  apply le_iSup_of_le P.stem.length
  refine le_iInf fun s => le_iInf fun hl => le_iInf fun e => ?_
  apply force_hit
  intro Q hQ hedge
  have hstem := stem_suffix hQ
  have hps : P.stem <:+ s :=
    List.suffix_of_suffix_length_le hstem ((List.suffix_cons e s).trans hedge) hl
  have he := P.closed (stem_mem hQ) (hps.trans (List.suffix_cons e s)) hedge
  have hs := P.closed he hps (List.suffix_cons e s)
  exact (h s hs e he).mono (value_mono (le_below hQ he hedge))

/-- The old-function clause in Boolean form, at the level of finite rows. -/
theorem eventual_domination (hU : HasProperties U) (g : B) :
    eventualRows (U := U) (fun _ e => ⨆ _ : Dominates g e, ⊤) = ⊤ := by
  apply Completion.eq_top_iff.mpr
  intro R
  apply le_iff_dense.mpr
  intro S _
  obtain ⟨Q, hQ, h⟩ := dominate_edges hU S g
  refine ⟨Q, hQ.1, force_eventual Q _ ?_⟩
  intro s hs e he
  exact le_iSup_of_le (h s hs e he) le_top

/-- Labels for possible finite subfamilies of the row prescribed by each
edge. Even outside the specified edge, a label is an arbitrary Boolean
value. -/
abbrev RowLabels (U : Ultrafilter Entry) :=
  ∀ s e, Small s e → Completion (Laver U)

noncomputable def validRows (z : RowLabels U) : Completion (Laver U) :=
  ⨅ s : Node, ⨅ e : Entry, hit (e :: s) ⇨ ⨆ u, z s e u

noncomputable def rowTest (z : RowLabels U) (a q : B) (s : Node) (e : Entry) :
    Completion (Laver U) :=
  ⨆ u : {u : Small s e // passes s e u.val a q}, z s e u.val

/-- Equation (9.2) as a Boolean implication for arbitrary Boolean labels.
The ground bound is chosen inside the join before the meet over all
ground delays. The cutoff can depend on the delay. -/
theorem row_uniformity (hU : HasProperties U) (z : RowLabels U) :
    validRows z ≤ ⨆ a : MonPlus, ⨅ q : BPlus, eventualRows (rowTest z a.val q.val) := by
  intro R hr
  have hR : value R ≤ validRows z := value_le_iff_mem.mpr hr
  apply value_le_iff_mem.mp
  apply forces_iSup_iff.mpr
  intro T ht
  have localCover (s : Node) (_ : s ∈ T.nodes) (e : Entry) (he : e :: s ∈ T.nodes) :
      Forces (value (T.below _ he)) (⨆ u, z s e u) := by
    have hz : value R ≤ hit (e :: s) ⇨ ⨆ u, z s e u :=
      hR.trans (iInf_le_of_le s (iInf_le _ e))
    exact (le_inf (value_mono ((below_le he).trans ht))
      (hit_of_suffix (List.suffix_refl _))).trans (le_himp_iff.mp hz)
  obtain ⟨Q, hQ, a, ha, h⟩ := boolean_rows hU T z localCover
  refine ⟨Q, hQ.1, ⟨a, ha⟩, le_iInf ?_⟩
  intro q
  apply le_iff_dense.mpr
  intro V hv
  obtain ⟨P, hp, hedges⟩ := h q.val q.property V hv
  exact ⟨P, hp.1, force_eventual P _ hedges⟩

end Michael.Ultra.Laver
