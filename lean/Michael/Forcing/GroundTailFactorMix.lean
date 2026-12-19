module

public import Michael.Forcing.GroundTailFactorSuccessor
public import Michael.Forcing.GroundQuotientSupport
public import Michael.Forcing.GroundHistorySuccessor

/-!
# Mixing an old alphabet along a new choice of letters

At stage j, pull a decision row for an earlier forcing back along its
projection.  The mixed name is a total condition, including outside the
domain where the projected value is specified.  Its *single* code agrees
in both order directions with every prescribed letter where decided.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R Q Z m F D K Y i t : M}

/-- Totalize a compatible family of total member names.  The greatest
member is used only on conditions incompatible with the whole family. -/
theorem groundRegularOrder.mix_default
    (hz : groundRegularOrder P R Q Z m) (ho : preorderOn P R)
    (hd : isSubset D P) (hf : functionOn F D)
    (hn : ∀ p x, graphAt F p x → groundName P x ∧ ∀ q, belongs q P → groundForceMem P R q x Q)
    (he : ∀ p x q y, graphAt F p x → graphAt F q y → groundCompatible R p q → x=y) :
    ∃ u, groundName P u ∧ (∀ q, belongs q P → groundForceMem P R q u Q) ∧
      ∀ p x, graphAt F p x → groundForceEq P R p u x := by
  obtain ⟨A,hA,_⟩ := hf.range
  obtain ⟨U,hU,hs⟩ := ground_name_pool (A:=A) (P:=P) (by
    intro x hx
    obtain ⟨p,hpx⟩ := (hA _).mp hx
    exact (hn p x hpx).1)
  obtain ⟨V,hm,hV⟩ := hz.2.2.1
  obtain ⟨B,hB,hb⟩ := hU.union hV
  let r := fun p x => graphAt F p x ∨ (x=m ∧ ¬ ∃ q, belongs q D ∧ groundCompatible R p q)
  let φ : Code 6 := graphAtF 0 4 5 ⊔ (sameF 5 1 ⊓ notQ (exQ (belongsF 6 2 ⊓ groundCompatibleF 3 4 6)))
  have hr (p x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,m,D,R] p) x) ↔ r p x := by
    simp only [φ,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      BoundedFormula.realize_sup,BoundedFormula.realize_inf,realize_graphAt,realize_same,
      realize_groundCompatible,realize_belongs]
    rfl
  obtain ⟨u,hu,h⟩ := ground_definable_mix ho hB φ ![F,m,D,R] r hr (by
    rintro p x q y (hp|⟨rfl,hp⟩) (hq|⟨rfl,hq⟩) hc
    · exact he p x q y hp hq hc
    · exact (hq ⟨p,hf.domain hp,hc.symm⟩).elim
    · exact (hp ⟨q,hf.domain hq,hc⟩).elim
    · rfl)
  have eq (p x) (hx : graphAt F p x) := h p (hd _ (hf.domain hx)) x
    ((hb _).mpr (.inl (hs _ ((hA _).mpr ⟨p,hx⟩)))) (.inl hx)
  refine ⟨u,hu,?_,eq⟩
  intro q hq
  apply groundForceMem.of_dense ho hq
  intro a ha _
  by_cases h' : ∃ p, belongs p D ∧ groundCompatible R a p
  · obtain ⟨p,hp,z,hza,hzp⟩ := h'
    obtain ⟨x,hx,_⟩ := hf.entry hp
    exact ⟨z,(ho.2.1 _ _ hza).1,hza,
      (((hn p x hx).2 p (hd p hp)).congr_left (eq p x hx).symm ho).strengthen ho hzp⟩
  · have e := h a ha m ((hb _).mpr (.inr hm)) (.inr ⟨rfl,h'⟩)
    exact ⟨a,ha,ho.1 _ ha,(hz.greatest ho ha).congr_left e.symm ho⟩

/-- Mix actual letters in a regular stage, not just names in the forcing language. -/
theorem groundRegularStage.mix_letters (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) (hd : isSubset D P) (hf : functionOn F D)
    (hY : ∀ p x, graphAt F p x → belongs x Y)
    (he : ∀ p x q y, graphAt F p x → graphAt F q y → groundCompatible R p q → x=y) :
    ∃ y, belongs y Y ∧ ∀ p x, graphAt F p x → atomLookup t p y x ∧ atomLookup t p x y := by
  obtain ⟨hz,J,C,U,b,d,hj,_,hc,hU,_,_,hd',ht⟩ := h
  obtain ⟨A,hA,ha⟩ := ground_uniformize Y (groundRegularDecodesF 0 1 2 3 4 5) ![P,R,Q,d] (by
    intro x hx
    simp only [realize_groundRegularDecodes]
    exact hd'.decodes hU hx)
  simp only [realize_groundRegularDecodes] at ha
  change ∀ x u, graphAt A x u → groundRegularDecodes P R Q d x u at ha
  obtain ⟨B,hB,hb⟩ := ground_uniformize D (exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)) ![F,A] (by
    intro p hp
    obtain ⟨x,hx,_⟩ := hf.entry hp
    obtain ⟨u,hu,_⟩ := hA.entry (hY p x hx)
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    exact ⟨u,x,hx,hu⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hb
  change ∀ p u, graphAt B p u → ∃ x, graphAt F p x ∧ graphAt A x u at hb
  obtain ⟨u,hu,hmem,heq⟩ := hz.mix_default ho hd hB (by
    intro p u hpu
    obtain ⟨x,_,hx⟩ := hb p u hpu
    exact ⟨(ha x u hx).name,fun _ => (ha x u hx).mem⟩) (by
    intro p v q w hp hq hpq
    obtain ⟨x,hpx,hx⟩ := hb p v hp
    obtain ⟨y,hqy,hy⟩ := hb q w hq
    obtain rfl := he p x q y hpx hqy hpq
    exact hA.single hx hy)
  obtain ⟨e,⟨hef,heu⟩,_⟩ := hU.code ho hz.1 hj hc hu hmem
  obtain ⟨y,hy,hye⟩ := hd'.1.2 e hef
  have hyu : groundRegularDecodes P R Q d y u := ⟨e,hye,heu⟩
  refine ⟨y,hy,?_⟩
  intro p x hpx
  have hp := hd _ (hf.domain hpx)
  obtain ⟨v,hv,_⟩ := hB.entry (hf.domain hpx)
  obtain ⟨z,hpz,hzv⟩ := hb p v hv
  obtain rfl := hf.single hpx hpz
  have hxv := ha x v hzv
  have ev := heq p v hv
  have r := hz.refl ho hp hu (hmem p hp)
  have same := groundForceEq.refl ho hp hu
  exact ⟨(ht.at_iff hp hy (hY p x hpx)).mpr
      ⟨u,v,hyu,hxv,r.congr ho hp hz.2.1 hu hu hu hxv.name same ev⟩,
    (ht.at_iff hp (hY p x hpx) hy).mpr
      ⟨v,u,hxv,hyu,r.congr ho hp hz.2.1 hu hu hxv.name hu ev same⟩⟩

variable {A B π c δ V W j : M}

/-- A new function's choice at j may depend on a generic at an earlier cut.
Mix it at stage j by pulling its decisions back along the projection. -/
theorem groundRegularStage.mix_row (h : groundRegularStage A B Q Z m K Y i t)
    (ho : preorderOn A B) (hπ : GroundProjection π A B P R)
    (hrow : groundDecisionTable R c δ V W) (hj : belongs j δ) :
    ∃ y, belongs y Y ∧ ∀ a p x, graphAt π a p → belongs x Y → groundDecision R c V W j p x →
      atomLookup t a y x ∧ atomLookup t a x y := by
  let r := fun a x => ∃ p, graphAt π a p ∧ belongs x Y ∧ groundDecision R c V W j p x
  obtain ⟨D,hD⟩ := ground_separate A
    (exQ (exQ (graphAtF 0 7 9 ⊓ (belongsF 8 1 ⊓ groundDecisionF 2 3 4 5 6 9 8)))) ![π,Y,R,c,V,W,j]
  have hd (a : M) : belongs a D ↔ belongs a A ∧ ∃ x, r a x := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs,realize_groundDecision]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize D
    (exQ (graphAtF 0 7 9 ⊓ (belongsF 8 1 ⊓ groundDecisionF 2 3 4 5 6 9 8))) ![π,Y,R,c,V,W,j] (by
      intro a ha
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs,realize_groundDecision]
      exact ((hd a).mp ha).2)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_groundDecision] at hf
  change ∀ a x, graphAt F a x → r a x at hf
  have unique (a x b y : M) (hx : r a x) (hy : r b y) (hh : groundCompatible B a b) : x = y := by
    obtain ⟨p,hp,_,hpx⟩ := hx
    obtain ⟨q,hq,_,hqy⟩ := hy
    obtain ⟨d,hda,hdb⟩ := hh
    obtain ⟨z,_,hz,_⟩ := hπ.graph.2 _ (ho.2.1 _ _ hda).1
    exact (hrow j hj).1 p x q y hpx hqy ⟨z,hπ.mono hz hp hda,hπ.mono hz hq hdb⟩
  obtain ⟨y,hy,hm⟩ := h.mix_letters ho (fun a ha => ((hd a).mp ha).1) hF (by
    intro a x hax
    obtain ⟨_,_,hx,_⟩ := hf a x hax
    exact hx) (fun a x b y hx hy => unique a x b y (hf a x hx) (hf b y hy))
  refine ⟨y,hy,?_⟩
  intro a p x hp hx hpx
  have ha := (show functionOn π A from ⟨P,hπ.graph⟩).domain hp
  have hax : r a x := ⟨p,hp,hx,hpx⟩
  obtain ⟨z,hz,_⟩ := hF.entry ((hd a).mpr ⟨ha,x,hax⟩)
  obtain rfl := unique a x a z hax (hf a z hz) ⟨a,ho.1 _ ha,ho.1 _ ha⟩
  exact hm a x hz

end Michael.Internal
