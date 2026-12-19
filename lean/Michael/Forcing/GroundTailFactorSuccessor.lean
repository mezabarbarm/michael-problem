module

public import Michael.Forcing.GroundTailFactorComposition

/-!
# Adjacent factors and arbitrary new decision tables

The evaluated last coordinate of an active condition has exact common
lifts: a specified simultaneous strengthening of two values is *equal*
to the value of an active common strengthening. This is stronger than
the compatibility statement about the original order. It allows one
to push even new decision tables, not just old tables, to the iterand.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {D E m A w : M} {F : GroundName P}

structure GroundCommonLift (S L P R f : M) : Prop where
  domain : ∀ s, belongs s S → ∃ u, graphAt f s u
  value : ∀ s u, graphAt f s u → belongs u P
  mono : ∀ {s d u v}, graphAt f s u → graphAt f d v → graphAt L s d → graphAt R u v
  lift : ∀ {s d u v z}, graphAt f s u → graphAt f d v → graphAt R z u → graphAt R z v →
    ∃ e, graphAt L e s ∧ graphAt L e d ∧ graphAt f e z

theorem GroundCommonLift.laver {f : M} (h : GroundCommonLift S L P R f)
    (hs : preorderOn S L) (hr : preorderOn P R) (hl : groundLaver P R w) :
    groundLaver S L w := by
  intro s hsS B W ht hf g hw
  obtain ⟨v,hv⟩ := h.domain s hsS
  obtain ⟨U,hU⟩ := ground_union₂ w B
  obtain ⟨T,hT⟩ := ground_table (n := 5) P U
    (exQ (graphAtF 0 8 5 ⊓ groundDecisionF 1 2 3 4 6 8 7)) ![f,L,s,B,W]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundDecision] at hT
  have eq (i : M) (hi : belongs i w) (u y : M) :
      groundDecision R v B T i u y ↔ ∃ d, graphAt f d u ∧ groundDecision L s B W i d y := by
    have hmem := (hU _).mpr (.inl hi)
    constructor
    · rintro ⟨hu,hy,e⟩
      exact (hT u (hr.2.1 _ _ hu).1 i hmem y ((hU _).mpr (.inr hy))).mp e
    · rintro ⟨d,hdu,hd⟩
      exact ⟨h.mono hdu hv hd.1,hd.2.1,
        (hT u (h.value d u hdu) i hmem y ((hU _).mpr (.inr hd.2.1))).mpr ⟨d,hdu,hd⟩⟩
  have test : groundDecisionTable R v w B T := by
    intro i hi
    constructor
    · rintro u y u' y' h₁ h₂ ⟨z,hz,hz'⟩
      obtain ⟨d,hd,hd'⟩ := (eq i hi _ _).mp h₁
      obtain ⟨e,he,he'⟩ := (eq i hi _ _).mp h₂
      obtain ⟨r,hrd,hre,_⟩ := h.lift hd he hz hz'
      exact (ht i hi).1 _ _ _ _ hd' he' ⟨r,hrd,hre⟩
    · intro u hu
      obtain ⟨d,hds,_,hd⟩ := h.lift hv hv hu hu
      obtain ⟨e,y,hed,he⟩ := (ht i hi).2 d hds
      obtain ⟨u',hu'⟩ := h.domain e (hs.2.1 _ _ hed).1
      exact ⟨u',y,h.mono hu' hd hed,(eq i hi _ _).mpr ⟨e,hu',he⟩⟩
  have finite : groundFiniteRows R v w B T := by
    intro i hi Y hy
    obtain ⟨X,hx,_⟩ := ground_possibilities L s B W i
    apply (hf i hi X hx).of_subset
    intro y hy'
    obtain ⟨u,hu⟩ := (hy y).mp hy'
    obtain ⟨d,_,hd⟩ := (eq i hi u y).mp hu
    exact (hx y).mpr ⟨d,hd⟩
  obtain ⟨u,hu,hthin⟩ := hl v (h.value s v hv) B T test finite g hw
  obtain ⟨d,hds,_,hd⟩ := h.lift hv hv hu hu
  refine ⟨d,hds,?_⟩
  intro i hi a ha X hx
  obtain ⟨Y,hy,_⟩ := ground_possibilities R u B T i
  apply embeds.of_subset _ (hthin i hi a ha Y hy)
  intro y hy'
  obtain ⟨e,he⟩ := (hx y).mp hy'
  obtain ⟨z,hz⟩ := h.domain e (hs.2.1 _ _ he.1).1
  have hz' := (eq i hi z y).mpr ⟨e,hz,hs.2.2 _ _ _ he.1 hds,he.2⟩
  exact (hy y).mpr ⟨z,h.mono hz hd he.1,hz'.2⟩

namespace groundTwoStep

variable (h : groundTwoStep P R S L D E m π A)

theorem common_lift (g : GroundFactor hg ho π S L Q Z) (hf : groundActiveGraph ho π A F) :
    GroundCommonLift Q Z (hg.interpret ho.preorder ⟨D,h.order.1⟩)
      (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) (hg.interpret ho.preorder F) := by
  refine ⟨?_,h.member hf hg,?_,?_⟩
  · intro u hu
    obtain ⟨s,p,hsp,hp,rfl⟩ := (g.carrier _).mp hu
    obtain ⟨y,hy,_⟩ := h.graph.entry ((show functionOn π S from ⟨P,h.projection.graph⟩).domain hsp)
    let y' : GroundName P := ⟨y,h.name _ _ hy⟩
    exact ⟨hg.interpret ho.preorder y',(hf.at_label hg).mpr ⟨⟨p,hp,hsp⟩,y',hy,rfl⟩⟩
  · intro x y u v hx hy hxy
    obtain ⟨s,_,_,_,rfl⟩ := (g.carrier _).mp (g.preorder.2.1 _ _ hxy).1
    obtain ⟨d,_,_,_,rfl⟩ := (g.carrier _).mp (g.preorder.2.1 _ _ hxy).2
    exact h.compare_active hf hg (g.down hxy) hx hy
  intro u₁ v₁ u v w hs hd hu hv
  obtain ⟨s,_,_,_,rfl,_⟩ := (hf G hg _ _).mp hs
  obtain ⟨d,_,_,_,rfl,_⟩ := (hf G hg _ _).mp hd
  obtain ⟨⟨a,ha,hsa⟩,y,hy,rfl⟩ := (hf.at_label hg).mp hs
  obtain ⟨⟨c,hc',hdc⟩,z,hz,rfl⟩ := (hf.at_label hg).mp hd
  obtain ⟨x,rfl⟩ := hg.interpret_surjective ho.preorder w
  have hmx := ((h.order.interpreted ho hg).2.1 _ _ hu).1
  obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder x ⟨D,h.order.1⟩).mp hmx
  obtain ⟨q,hq,hxy⟩ := (hg.interpreted_graph ho.preorder ⟨E,h.order.2.1⟩ x y).mp hu
  obtain ⟨r,hr,hxz⟩ := (hg.interpreted_graph ho.preorder ⟨E,h.order.2.1⟩ x z).mp hv
  obtain ⟨i,hi,hia,hic⟩ := hg.directed ha hc'
  obtain ⟨j,hj,hjq,hjr⟩ := hg.directed hq hr
  obtain ⟨k,hk,hki,hkj⟩ := hg.directed hi hj
  obtain ⟨l,hl,hlk,hlp⟩ := hg.directed hk hp
  have hli := ho.2.2.1 _ _ _ hlk hki
  have hlj := ho.2.2.1 _ _ _ hlk hkj
  obtain ⟨e,t,hπ,ht,he⟩ := h.append _ _ (hm.strengthen ho.preorder hlp)
  have act := g.active.mpr ⟨l,hl,hπ⟩
  let t' : GroundName P := ⟨t,h.name _ _ ht⟩
  exact ⟨_,g.up act (h.refine ho.preorder hπ ht hy hsa (ho.2.2.1 _ _ _ hli hia) he x.property
    (hxy.strengthen ho.preorder (ho.2.2.1 _ _ _ hlj hjq))),
    g.up act (h.refine ho.preorder hπ ht hz hdc (ho.2.2.1 _ _ _ hli hic) he x.property
    (hxz.strengthen ho.preorder (ho.2.2.1 _ _ _ hlj hjr))),
    (hf.at_label hg).mpr ⟨⟨l,hl,hπ⟩,t',ht,
      (hg.interpret_eq ho.preorder t' x).mpr ⟨l,hl,he⟩ |>.symm⟩⟩

theorem factor_laver [Countable M] (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (hl : groundLaver (hg.interpret ho.preorder ⟨D,h.order.1⟩)
      (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) (hg.embed ho w)) :
    hg.hasFactorLaver ho π S L w := by
  let _ := hg.zfc ho
  obtain ⟨Q,Z,g⟩ := h.projection.factor h.preorder hg ho
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  exact ⟨_,_,g,(h.common_lift g (F := f) hf).laver g.preorder (h.order.interpreted ho hg).preorder hl⟩

end groundTwoStep
end Michael.Internal
