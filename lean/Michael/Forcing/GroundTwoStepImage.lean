module

public import Michael.Forcing.GroundTwoStep

/-!
# Density and compatibility at a successor

In every prefix generic, the values of active conditions in an old
dense set are dense in the new coordinate. Compatible values of two
active conditions yield a common refinement of those conditions.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p a c s d y z x D : M}
variable {G : Set M} {ho : forcingOrder P R b} {f : GroundName P}

theorem groundRegularOrder.interpreted (hz : groundRegularOrder P R Q Z m)
    (ho : forcingOrder P R b) (hg : GroundGeneric P R G) :
    forcingOrder (hg.interpret ho.preorder ⟨Q,hz.1⟩)
      (hg.interpret ho.preorder ⟨Z,hz.2.1⟩)
      (hg.interpret ho.preorder ⟨m,hz.2.2.1⟩) := by
  let v : Fin 3 → GroundName P := ![⟨Q,hz.1⟩,⟨Z,hz.2.1⟩,⟨m,hz.2.2.1⟩]
  have he : Subtype.val ∘ v = ![Q,Z,m] := by funext i; fin_cases i <;> rfl
  have h := (hg.truth ho.preorder (forcingOrderF (0 : Fin 3) 1 2) v).mpr
    ⟨b,hg.top_mem ho,by rw [he]; exact hz.2.2.2 _ ho.2.2.2.1⟩
  rw [realize_forcingOrder] at h
  exact h

theorem groundActiveGraph.at_label (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    {v : hg.Extension ho.preorder} :
    graphAt (hg.interpret ho.preorder f) (hg.embed ho s) v ↔
      (∃ p ∈ G, graphAt π s p) ∧ ∃ y : GroundName P, graphAt A s y.val ∧
        v = hg.interpret ho.preorder y := by
  rw [hf _ hg]
  constructor
  · rintro ⟨s',p,hs,hp,e,h⟩
    obtain rfl := hg.embed_injective ho e
    exact ⟨⟨p,hp,hs⟩,h⟩
  · rintro ⟨⟨p,hp,hs⟩,h⟩
    exact ⟨s,p,hs,hp,rfl,h⟩

namespace groundTwoStep

variable (h : groundTwoStep P R S L Q Z m π A)

theorem member (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    (u v : hg.Extension ho.preorder) (e : graphAt (hg.interpret ho.preorder f) u v) :
    belongs v (hg.interpret ho.preorder ⟨Q,h.order.1⟩) := by
  obtain ⟨s,p,_,hp,_,y,hy,rfl⟩ := (hf G hg _ _).mp e
  exact (hg.interpret_mem ho.preorder y ⟨Q,h.order.1⟩).mpr
    ⟨p,hp,h.mem s y.val hy p (hg.domain hp)⟩

theorem compare_active (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    {u v : hg.Extension ho.preorder} (e : graphAt L s d)
    (hs : graphAt (hg.interpret ho.preorder f) (hg.embed ho s) u)
    (hd : graphAt (hg.interpret ho.preorder f) (hg.embed ho d) v) :
    graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) u v := by
  obtain ⟨⟨a,ha,hsa⟩,y,hy,rfl⟩ := (hf.at_label hg).mp hs
  obtain ⟨⟨c,_,hdc⟩,z,hz,rfl⟩ := (hf.at_label hg).mp hd
  exact (hg.interpreted_graph ho.preorder ⟨Z,h.order.2.1⟩ y z).mpr
    ⟨a,ha,((h.compare _ _ _ _ _ _ hsa hdc hy hz).mp e).2⟩

theorem dense_image (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    (hd : groundDense S L D) {E : hg.Extension ho.preorder}
    (he : groundGraphImage (hg.interpret ho.preorder f) (hg.embed ho D) E) :
    groundDense (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
      (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) E := by
  let _ := hg.zfc ho
  constructor
  · intro v hv
    obtain ⟨u,_,e⟩ := (he _).mp hv
    exact h.member hf hg u v e
  · intro u hu
    obtain ⟨x,rfl⟩ := hg.interpret_surjective ho.preorder u
    obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder x ⟨Q,h.order.1⟩).mp hu
    obtain ⟨s,y,hs,hy,hxy⟩ := h.append _ _ hm
    obtain ⟨d,hdD,hds,a,ha,hda⟩ := h.projection.meet_below ho.preorder h.preorder hs hg hp hd
    obtain ⟨z,hz,_⟩ := h.graph.entry (hd.1 d hdD)
    let y' : GroundName P := ⟨y,h.name _ _ hy⟩
    let z' : GroundName P := ⟨z,h.name _ _ hz⟩
    have es := (hf.at_label (s := s) (v := hg.interpret ho.preorder y') hg).mpr
      ⟨⟨p,hp,hs⟩,y',hy,rfl⟩
    have ed := (hf.at_label (s := d) (v := hg.interpret ho.preorder z') hg).mpr
      ⟨⟨a,ha,hda⟩,z',hz,rfl⟩
    have e := (hg.interpret_eq ho.preorder y' x).mpr ⟨p,hp,hxy⟩
    refine ⟨_,(he _).mpr ⟨_,(hg.embed_mem ho d D).mpr hdD,ed⟩,?_⟩
    rw [← e]
    exact h.compare_active hf hg hds ed es

include h in
theorem refine (hr : preorderOn P R) (ha : graphAt π s a)
    (hy : graphAt A s y) (hz : graphAt A d z) (hc : graphAt π d c)
    (hac : graphAt R a c) (he : groundForceEq P R a y x) (hx : groundName P x)
    (hxy : groundForcedGraph P R a Z x z) : graphAt L s d := by
  have haP := (hr.2.1 _ _ hac).1
  have hn := h.name _ _ hz
  exact (h.compare _ _ _ _ _ _ ha hc hy hz).mpr ⟨hac,
    hxy.congr hr haP h.order.2.1 hx hn (h.name _ _ hy) hn he.symm
      (groundForceEq.refl hr haP hn)⟩

theorem compatible (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    {u v : hg.Extension ho.preorder}
    (hs : graphAt (hg.interpret ho.preorder f) (hg.embed ho s) u)
    (hd : graphAt (hg.interpret ho.preorder f) (hg.embed ho d) v)
    (hc : groundCompatible (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) u v) :
    groundCompatible L s d := by
  obtain ⟨⟨a,ha,hsa⟩,y,hy,rfl⟩ := (hf.at_label hg).mp hs
  obtain ⟨⟨c,hc',hdc⟩,z,hz,rfl⟩ := (hf.at_label hg).mp hd
  obtain ⟨w,hu,hv⟩ := hc
  obtain ⟨x,rfl⟩ := hg.interpret_surjective ho.preorder w
  have horder := h.order.interpreted ho hg
  have hmx := (horder.2.1 _ _ hu).1
  obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder x ⟨Q,h.order.1⟩).mp hmx
  obtain ⟨q,hq,hxy⟩ := (hg.interpreted_graph ho.preorder ⟨Z,h.order.2.1⟩ x y).mp hu
  obtain ⟨r,hr,hxz⟩ := (hg.interpreted_graph ho.preorder ⟨Z,h.order.2.1⟩ x z).mp hv
  obtain ⟨i,hi,hia,hic⟩ := hg.directed ha hc'
  obtain ⟨j,hj,hjq,hjr⟩ := hg.directed hq hr
  obtain ⟨k,hk,hki,hkj⟩ := hg.directed hi hj
  obtain ⟨l,_,hlk,hlp⟩ := hg.directed hk hp
  have hli := ho.2.2.1 _ _ _ hlk hki
  have hlj := ho.2.2.1 _ _ _ hlk hkj
  obtain ⟨e,t,hπ,ht,he⟩ := h.append _ _ (hm.strengthen ho.preorder hlp)
  exact ⟨e,h.refine ho.preorder hπ ht hy hsa (ho.2.2.1 _ _ _ hli hia) he x.property
    (hxy.strengthen ho.preorder (ho.2.2.1 _ _ _ hlj hjq)),
    h.refine ho.preorder hπ ht hz hdc (ho.2.2.1 _ _ _ hli hic) he x.property
    (hxz.strengthen ho.preorder (ho.2.2.1 _ _ _ hlj hjr))⟩

end groundTwoStep
end Michael.Internal
