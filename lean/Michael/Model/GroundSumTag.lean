module

public import Michael.Model.GroundSumAdvance
public import Michael.Forcing.GroundOpEnumeration
public import Michael.Forcing.GroundRealTrace

/-! # Selecting a named lottery tag at an actual successor stage

The prefix condition is unchanged. The tag may be a name, and is required
to be admissible only below the chosen prefix. The size test in the sum is
discharged by the prefix continuum bound, under properness of the full order.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {P R b w W K κ I C T H Z t δ F Q V m Y i g p a : M}

theorem GroundGeneric.embed_monPlus {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (ha : groundMonPlus w a) :
    groundMonPlus (hg.embed ho w) (hg.embed ho a) := by
  refine ⟨hg.embed_function ho ha.1,?_,?_⟩
  · intro j k x y hjk hx hy
    obtain ⟨j',x',hx',rfl,rfl⟩ := (hg.graph_embed_iff ho a j x).mp hx
    obtain ⟨k',y',hy',rfl,rfl⟩ := (hg.graph_embed_iff ho a k y).mp hy
    exact (hg.embed_subset ho x' y').mpr
      (ha.2.1 j' k' x' y' ((hg.embed_mem ho j' k').mp hjk) hx' hy')
  · intro j x hx
    obtain ⟨j',x',hx',rfl,rfl⟩ := (hg.graph_embed_iff ho a j x).mp hx
    exact (hg.embed_subset ho j' x').mpr (ha.2.2 j' x' hx')

theorem groundSum.tag_pair (hq : groundSum w Q V m) (hw : omegaSet w)
    (ha : isEmptySet a ∨ groundMonPlus w a) :
    ∃ z, belongs z Q ∧ ∃ y, pairCode z a y := by
  obtain ⟨D,U,⟨_,_,X,_,hd⟩,⟨_,_,_,_,l,_,hu⟩,J,L,hJ,hL,h⟩ := hq
  have hJ' := (hJ a).mpr ha
  rcases ha with e | e
  · obtain ⟨z,hz⟩ := pairCode_exists a l
    exact ⟨z,h.pair_mem hJ' ((hL.2 a hJ' U).mpr (.inl ⟨e,rfl⟩))
      (hu.laws hw).1.2.2.2.1 hz,l,hz⟩
  · obtain ⟨z,hz⟩ := pairCode_exists a X
    exact ⟨z,h.pair_mem hJ' ((hL.2 a hJ' D).mpr (.inr ⟨e.nonempty hw,rfl⟩))
      hd.order.2.2.2.1 hz,X,hz⟩

def groundTagPairF : Code 3 := belongsF 2 0 ⊓ exQ (pairCodeF 2 1 3)

omit [M ⊨ ZFC.theory] in
theorem realize_groundTagPair (v : Fin 3 → M) :
    groundTagPairF.Realize default v ↔ belongs (v 2) (v 0) ∧ ∃ y, pairCode (v 2) (v 1) y := by
  simp only [groundTagPairF,BoundedFormula.realize_inf,realize_belongs,exQ,
    BoundedFormula.realize_ex,realize_pairCode]
  rfl

variable [Countable M]

set_option maxHeartbeats 850000 in
theorem groundSumIteration.tag_letter
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper H Z w)
    (hδ : belongs δ κ) (hf : groundPrefixStage H Z T C w δ P R b F)
    {S : M} (hstep : groundIterandSpec groundSumStepF ![K] δ S P R b Q V m)
    (hz : groundRegularOrder P R Q V m)
    {J B U v d : M} (hj : groundChildren J Q) (hc : groundRegularCarrier P R B)
    (hu : groundRegularMembers P R Q J B U) (hd : groundRegularReader U K i v Y d)
    (hP : belongs p P) (j : GroundName P)
    (ha : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      isEmptySet (hg.interpret hf.order.preorder j) ∨
        groundMonPlus (hg.embed hf.order w) (hg.interpret hf.order.preorder j)) :
    ∃ x, belongs x Y ∧ ∃ z, groundRegularDecodes P R Q d x z ∧
      groundForces P R groundTagPairF p ![Q,j.val,z] := by
  let ho := hf.order
  let q : GroundName P := ⟨Q,hz.1⟩
  let u : Fin 2 → GroundName P := ![q,j]
  obtain ⟨z,hz'⟩ := groundMaximum_generics ho.preorder hP groundTagPairF u (by
    intro G hg hpg
    let _ := hg.zfc ho
    obtain ⟨l,hl⟩ := (h.actual_step hs hp hδ hf hg hz hstep).tag_pair
      (hg.embed_omega ho hs.omega) (ha G hg hpg)
    refine ⟨l,?_⟩
    rw [realize_groundTagPair]
    exact hl)
  have hmem : groundForceMem P R p z.val Q := by
    apply groundForceMem.of_dense ho.preorder hP
    intro c hc' hcp
    obtain ⟨G,hcg,hg⟩ := exists_groundGeneric ho.preorder hc'
    have hh := hz' G hg (hg.upward hcg hcp)
    rw [realize_groundTagPair] at hh
    have hm : belongs (hg.interpret ho.preorder z) (hg.interpret ho.preorder q) := hh.1
    obtain ⟨r,hr,hrm⟩ := (hg.interpret_mem ho.preorder z q).mp hm
    obtain ⟨s,hsg,hsc,hsr⟩ := hg.directed hcg hr
    exact ⟨s,hg.domain hsg,hsc,hrm.strengthen ho.preorder hsr⟩
  obtain ⟨x,hx,y,hy,he⟩ := hd.local_letter ho.preorder hz hj hc hu hmem
  refine ⟨x,hx,y,hy,?_⟩
  let r : GroundName P := ⟨y,hy.name⟩
  let a : Fin 3 → GroundName P := ![q,j,r]
  have eq : Subtype.val ∘ a = ![Q,j.val,y] := by funext k; fin_cases k <;> rfl
  rw [← eq]
  apply (groundForces_iff_generics ho.preorder hP groundTagPairF a).mpr
  intro G hg hpg
  have eq' : hg.interpret ho.preorder ∘ a =
      Fin.snoc (hg.interpret ho.preorder ∘ u) (hg.interpret ho.preorder z) := by
    have e := (hg.interpret_eq ho.preorder r z).mpr ⟨p,hpg,he⟩
    funext k; fin_cases k
    · rfl
    · rfl
    · exact e
  rw [eq']
  exact hz' G hg hpg

end Michael.Internal
