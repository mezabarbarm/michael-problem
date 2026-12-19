module

public import Michael.Forcing.GroundRelativeLaverPredensityTarget

/-!
# A single master respects a varying label

The compatibility statement is local at every generic through the
projection of r. If that projection already decides the name, this
upgrades to the literal order on a separative stage.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

def groundNamedAdvance (ho : forcingOrder P R b) (S L π U : M) : Prop :=
  ∀ p, belongs p P → groundMasterOn P R U p → ∀ N : GroundName P,
    (∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ x, belongs x U ∧ belongs x S ∧ hg.interpret ho.preorder N = hg.embed ho x ∧
        ∃ a ∈ G, graphAt π x a) →
    ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧
      ∀ r a, graphAt L r s → graphAt π r a →
        ∀ (G : Set M) (hg : GroundGeneric P R G), a ∈ G →
          ∀ x, hg.interpret ho.preorder N = hg.embed ho x → groundCompatible L r x

variable [Countable M]

theorem groundTwoStep.named_advance (h : groundTwoStep P R S L Q Z m π A)
    (ho : forcingOrder P R b) (hw : omegaSet w)
    (hb : groundParameters P R B) (hsB : isSubset S B)
    (hsb : ∀ D, isSubset D S → belongs D B)
    (hp : ∀ (G : Set M) (hg : GroundGeneric P R G),
      groundProper (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    groundClosedSets w B (groundNamedAdvance ho S L π) := by
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  have hact : groundActiveGraph ho π A f := hf
  apply ((h.fiber_closed hact hw hb hp).and hw (groundClosedSets.label_singletons hw B)).imp
  rintro U _ _ ⟨hc,hcl⟩ p hp hm N hn
  have hsing (x : M) (hxs : belongs x S) (hxu : belongs x U) :
      ∃ D, belongs D U ∧ singletonSet D x := by
    obtain ⟨D,hD⟩ := doubleton_exists x x
    have he := singleton_iff.mpr hD
    exact ⟨D,hcl x hxu D (hsb D (fun y hy => ((he y).mp hy).symm ▸ hxs)) he,he⟩
  obtain ⟨s,hsp,ht⟩ := h.named_target hact hsB hsing hp N hn (hc _ hm)
  have refines (r a : M) (hr : graphAt L r s) (hra : graphAt π r a)
      (G : Set M) (hg : GroundGeneric P R G) (haG : a ∈ G) :
      ∃ u v : hg.Extension ho.preorder,
        graphAt (hg.interpret ho.preorder f) (hg.embed ho r) u ∧
        graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) u v ∧
        (∃ z, graphAt (hg.interpret ho.preorder f) (hg.interpret ho.preorder N) z ∧
          graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) v z) ∧
        groundFiberMaster (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
          (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
          (hg.interpret ho.preorder f) (hg.embed ho U) v := by
    obtain ⟨v,hv,hv'⟩ := ht G hg (hg.upward haG (h.projection.mono hra hsp hr))
    obtain ⟨y,hy,_⟩ := h.graph.entry (h.preorder.2.1 _ _ hr).1
    let z : GroundName P := ⟨y,h.name _ _ hy⟩
    have hu := (hact.at_label (s := r) (v := hg.interpret ho.preorder z) hg).mpr
      ⟨⟨a,haG,hra⟩,z,hy,rfl⟩
    exact ⟨_,v,hu,h.compare_active hact hg hr hu hv,hv'⟩
  refine ⟨s,hsp,?_,?_⟩
  · intro D hdu hd r hr
    obtain ⟨a,ha,hra,_⟩ := h.projection.graph.2 r (h.preorder.2.1 _ _ hr).1
    obtain ⟨G,haG,hg⟩ := exists_groundGeneric ho.preorder ha
    obtain ⟨u,v,hu,huv,_,hmaster⟩ := refines r a hr hra G hg haG
    let _ := hg.zfc ho
    obtain ⟨E,he,_⟩ := ground_fiber_image (h.member hact hg) (hg.embed ho D)
    have hdB : isSubset D B := fun _ e => hsB _ (hd.1 _ e)
    obtain ⟨d,hdU,hdD,y,hdy,hcomp⟩ := hmaster _ ((hg.embed_mem ho D U).mpr hdu)
      ((hg.embed_subset ho D B).mpr hdB) E he (h.dense_image hact hg hd he) _ huv
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho d U).mp hdU
    exact ⟨x,hx,(hg.embed_mem ho x D).mp hdD,h.compatible hact hg hu hdy hcomp⟩
  · intro r a hr hra G hg haG x hx
    obtain ⟨u,v,hu,huv,⟨z,hz,hvz⟩,_⟩ := refines r a hr hra G hg haG
    rw [hx] at hz
    have hZ := h.order.interpreted ho hg
    exact h.compatible hact hg hu hz
      ⟨u,hZ.1 _ (hZ.2.1 _ _ huv).1,hZ.2.2.1 _ _ _ huv hvz⟩

theorem groundNamedAdvance.decided {ho : forcingOrder P R b}
    (h : groundNamedAdvance ho S L π U) (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) (hsep : separativeOn S L)
    (hp : belongs p P) (hm : groundMasterOn P R U p) (N : GroundName P)
    (hn : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ x, belongs x U ∧ belongs x S ∧ hg.interpret ho.preorder N = hg.embed ho x ∧
        ∃ a ∈ G, graphAt π x a) :
    ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧
      ∀ r a x, graphAt L r s → graphAt π r a → belongs x S →
        (∀ (G : Set M) (hg : GroundGeneric P R G), a ∈ G →
          hg.interpret ho.preorder N = hg.embed ho x) → graphAt L r x := by
  obtain ⟨s,hsp,hs,hr⟩ := h p hp hm N hn
  refine ⟨s,hsp,hs,?_⟩
  intro r a x hrs hra hx hc
  by_contra hne
  obtain ⟨t,ht,htr,hinc⟩ := hsep r x (hl.2.1 _ _ hrs).1 hx hne
  obtain ⟨c,hcP,htc,_⟩ := hπ.graph.2 t ht
  obtain ⟨G,hcg,hg⟩ := exists_groundGeneric ho.preorder hcP
  obtain ⟨z,hzt,hzx⟩ := hr t c (hl.2.2 _ _ _ htr hrs) htc G hg hcg x
    (hc G hg (hg.upward hcg (hπ.mono htc hra htr)))
  exact hinc z (hl.2.1 _ _ hzt).1 hzt hzx

end Michael.Internal
