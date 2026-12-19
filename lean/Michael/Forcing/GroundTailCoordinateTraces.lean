module

public import Michael.Forcing.GroundTailFactorSuccessor
public import Michael.Forcing.GroundLotteryComponentTrace

/-! # The actual coordinate generic has the same traces as its quotient -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {S L P R f b c : M} {G J : Set M}

theorem GroundCommonLift.image_mem
    (hl : GroundCommonLift S L P R f)
    (hg : GroundGeneric S L G) (ho : preorderOn S L) (hr : preorderOn P R)
    (himage : ∀ a, a ∈ J ↔ ∃ s ∈ G, ∃ u, graphAt f s u ∧ graphAt R u a)
    {d a : M} (hd : graphAt f d a) (ha : a ∈ J) : d ∈ G := by
  obtain ⟨s,hs,u,hsu,hua⟩ := (himage a).mp ha
  obtain ⟨D,hD⟩ := ground_separate S (graphAtF 0 2 1) ![L,d]
  have he (x : M) : belongs x D ↔ belongs x S ∧ graphAt L x d := by
    rw [hD,realize_graphAt]
    rfl
  obtain ⟨t,ht,hD'⟩ := hg.local_meet ho hs D (by
    intro x hx hxs
    obtain ⟨v,hxv⟩ := hl.domain x hx
    have hvu := hl.mono hxv hsu hxs
    obtain ⟨e,hex,hed,_⟩ := hl.lift hxv hd
      (hr.1 _ (hl.value _ _ hxv)) (hr.2.2 _ _ _ hvu hua)
    exact ⟨e,hex,(he e).mpr ⟨(ho.2.1 _ _ hex).1,hed⟩⟩)
  exact hg.upward ht ((he t).mp hD').2

theorem GroundCommonLift.image_traces
    (hl : GroundCommonLift S L P R f)
    (hg : GroundGeneric S L G) (ho : forcingOrder S L b)
    (hj : GroundGeneric P R J) (hr : forcingOrder P R c)
    (himage : ∀ a, a ∈ J ↔ ∃ s ∈ G, ∃ u, graphAt f s u ∧ graphAt R u a) :
    GroundTailTrace (hg.embed ho) (hj.embed hr) ∧ GroundTailTrace (hj.embed hr) (hg.embed ho) := by
  have up (s u : M) (hs : s ∈ G) (hsu : graphAt f s u) : u ∈ J :=
    (himage u).mpr ⟨s,hs,u,hsu,hr.preorder.1 _ (hl.value _ _ hsu)⟩
  refine ⟨hg.trace_of_filter_relation hj ho hr (F := f) ?_ ?_,?_⟩
  · intro s hs
    obtain ⟨u,hu⟩ := hl.domain s (hg.domain hs)
    exact ⟨s,hs,ho.preorder.1 _ (hg.domain hs),u,up s u hs hu,hu⟩
  · intro d a ha hda
    exact hl.image_mem hg ho.preorder hr.preorder himage hda ha
  · obtain ⟨g,hg'⟩ := ground_graph P S (graphAtF 0 2 1) ![f]
    have rel (u s : M) (hu : belongs u P) (hs : belongs s S) :
        graphAt g u s ↔ graphAt f s u := by
      obtain ⟨z,hz⟩ := pairCode_exists u s
      rw [graphAt_iff hz]
      constructor
      · intro h
        obtain ⟨u',_,s',_,hu's',hz'⟩ := (hg' z).mp h
        obtain ⟨rfl,rfl⟩ := hz.inj hz'
        exact (realize_graphAt _ _ _ _ _).mp hu's'
      · intro h
        exact (hg' z).mpr ⟨u,hu,s,hs,(realize_graphAt _ _ _ _ _).mpr h,hz⟩
    refine hj.trace_of_filter_relation hg hr ho (F := g) ?_ ?_
    · intro a ha
      obtain ⟨s,hs,u,hsu,hua⟩ := (himage a).mp ha
      exact ⟨u,up s u hs hsu,hua,s,hs,(rel _ _ (hl.value _ _ hsu) (hg.domain hs)).mpr hsu⟩
    · intro a s hs has
      have has' := has
      obtain ⟨z,hz,hzs⟩ := has
      obtain ⟨a',ha',s',_,_,hpair⟩ := (hg' z).mp hz
      obtain ⟨rfl,rfl⟩ := hzs.inj hpair
      exact up s a hs ((rel _ _ ha' (hg.domain hs)).mp has')

end Michael.Internal
