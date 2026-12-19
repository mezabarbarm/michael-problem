module

public import Michael.Forcing.GroundTwoStepImage
public import Michael.Forcing.GroundClosedDecisions

/-!
# Advancing a master while preserving the prefix

A request is any old set of conditions whose projections are predense
below the given master. A single appended coordinate is chosen to meet
the request and all the old dense tests.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R b S L π A Q Z m p s U W B w : M}

def groundMasterAdvance (P R S L π U : M) : Prop :=
  ∀ p, belongs p P → groundMasterOn P R U p → ∀ W, belongs W U → isSubset W S →
    groundProjectedPredense R π W p →
      ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧ groundHitBelow L W s

def groundMasterAdvanceF (P R S L π U : Fin n) : Code n :=
  let p := Fin.last n
  let W := Fin.last (n+1)
  let s := Fin.last (n+2)
  let l := fun k : Fin n => k.castSucc.castSucc
  let j := fun k : Fin n => (l k).castSucc
  allQ (impQ (belongsF p P.castSucc)
    (impQ (groundMasterOnF P.castSucc R.castSucc U.castSucc p)
      (allQ (impQ (belongsF W (l U)) (impQ (isSubsetF W (l S))
        (impQ (groundProjectedPredenseF (l R) (l π) W p.castSucc)
          (exQ (graphAtF (j π) s p.castSucc.castSucc ⊓
            (groundMasterOnF (j S) (j L) (j U) s ⊓ groundHitBelowF (j L) W.castSucc s)))))))))

theorem realize_groundMasterAdvance (P R S L π U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundMasterAdvanceF P R S L π U).Realize a v ↔
      groundMasterAdvance (v P) (v R) (v S) (v L) (v π) (v U) := by
  simp only [groundMasterAdvanceF,groundMasterAdvance,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_groundMasterOn,realize_isSubset,
    realize_groundProjectedPredense,realize_graphAt,realize_groundHitBelow,
    Fin.snoc_last,Fin.snoc_castSucc]

namespace groundTwoStep

variable [M ⊨ ZFC.theory] [Countable M]
variable (h : groundTwoStep P R S L Q Z m π A)
variable {ho : forcingOrder P R b} {f : GroundName P}

theorem fiber_closed (hf : groundActiveGraph ho π A f) (hw : omegaSet w)
    (hb : groundParameters P R B)
    (hp : ∀ (G : Set M) (hg : GroundGeneric P R G),
      groundProper (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    groundClosedSets w B (fun U => ∀ p, groundMasterOn P R U p →
      ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
        groundFiberClosed (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
          (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
          (hg.embed ho B) (hg.interpret ho.preorder f) (hg.embed ho U)) := by
  let v : Fin 5 → GroundName P := ![⟨Q,h.order.1⟩,⟨Z,h.order.2.1⟩,ho.check B,f,ho.check w]
  obtain ⟨F,hF⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1
    (groundFiberOpsF 0 1 2 3 4 5) v (by
      intro G hg _
      let _ := hg.zfc ho
      simp only [realize_groundFiberOps]
      exact (hp G hg).fiber_ops (hg.embed_omega ho hw) (hg.embed ho B) (h.member hf hg))
  have hF' (G : Set M) (hg : GroundGeneric P R G) :
      groundFiberOps (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
        (hg.embed ho B) (hg.interpret ho.preorder f) (hg.embed ho w)
        (hg.interpret ho.preorder F) :=
    (realize_groundFiberOps _ _ _ _ _ _ _ _).mp (hF G hg (hg.top_mem ho))
  have hc := groundClosedSets.op_lift hw hb ho (X := B) (fun _ => id)
    ⟨b,hb.1 _ ho.2.2.2.1⟩ F (fun G hg => (hF' G hg).1)
  apply hc.imp
  intro U hu hc hcl p hm G hg hpg
  exact (hF' G hg).2 _ ((hg.embed_subset ho U B).mpr hu) (hg.embed_embeds ho hc)
    (hcl p hm G hg hpg U (fun x => ⟨fun hx => ⟨hx,hu x hx⟩,And.left⟩))

theorem target (hf : groundActiveGraph ho π A f)
    (hsB : isSubset S B) (hwU : belongs W U)
    (hwS : isSubset W S) (hp : belongs p P) (hpre : groundProjectedPredense R π W p)
    (hc : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundFiberClosed (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
        (hg.embed ho B) (hg.interpret ho.preorder f) (hg.embed ho U)) :
    ∃ s, graphAt π s p ∧ ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ u, graphAt (hg.interpret ho.preorder f) (hg.embed ho s) u ∧
        groundFiberTarget (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
          (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
          (hg.interpret ho.preorder f) (hg.embed ho U) (hg.embed ho W) u := by
  let v : Fin 6 → GroundName P :=
    ![⟨Q,h.order.1⟩,⟨Z,h.order.2.1⟩,ho.check B,f,ho.check U,ho.check W]
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder hp
    (groundFiberTargetF 0 1 2 3 4 5 6) v (by
      intro G hg hpg
      simp only [realize_groundFiberTarget]
      apply hc G hg hpg _ ((hg.embed_mem ho W U).mpr hwU)
        ((hg.embed_subset ho W B).mpr (fun x hx => hsB _ (hwS _ hx)))
      obtain ⟨s,hsW,a,ha,hsa⟩ := hpre.meet hpg hg ho.preorder
      obtain ⟨y,hy,_⟩ := h.graph.entry (hwS _ hsW)
      let q : GroundName P := ⟨y,h.name _ _ hy⟩
      exact ⟨_,(hg.embed_mem ho s W).mpr hsW,hg.interpret ho.preorder q,
        (hf.at_label hg).mpr ⟨⟨a,ha,hsa⟩,q,hy,rfl⟩⟩)
  have hz' (G : Set M) (hg : GroundGeneric P R G) (hpg : p ∈ G) :
      groundFiberTarget (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
        (hg.interpret ho.preorder f) (hg.embed ho U) (hg.embed ho W)
        (hg.interpret ho.preorder z) :=
    (realize_groundFiberTarget _ _ _ _ _ _ _ _ _).mp (hz G hg hpg)
  have hmem : groundForceMem P R p z.val Q := by
    let u : Fin 2 → GroundName P := ![z,⟨Q,h.order.1⟩]
    have hm := (groundForces_iff_generics ho.preorder hp (belongsF (0 : Fin 2) 1) u).mpr (by
      intro G hg hpg
      obtain ⟨⟨_,_,_,_,e⟩,_⟩ := hz' G hg hpg
      exact (realize_belongs _ _ _ _).mpr (((h.order.interpreted ho hg).2.1 _ _ e).1))
    exact hm
  obtain ⟨s,y,hπ,hy,he⟩ := h.append p z.val hmem
  refine ⟨s,hπ,fun G hg hpg => ⟨_,?_,hz' G hg hpg⟩⟩
  exact (hf.at_label hg).mpr ⟨⟨p,hpg,hπ⟩,⟨y,h.name _ _ hy⟩,hy,
    ((hg.interpret_eq ho.preorder _ z).mpr ⟨p,hpg,he⟩).symm⟩

theorem advance (ho : forcingOrder P R b) (hw : omegaSet w)
    (hb : groundParameters P R B) (hsB : isSubset S B)
    (hp : ∀ (G : Set M) (hg : GroundGeneric P R G),
      groundProper (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    groundClosedSets w B (groundMasterAdvance P R S L π) := by
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  have hact : groundActiveGraph ho π A f := hf
  apply (h.fiber_closed hact hw hb hp).imp
  intro U _ _ hc p hp hm W hwU hwS hpre
  obtain ⟨s,hsp,ht⟩ := h.target hact hsB hwU hwS hp hpre (hc _ hm)
  have refine_point (r : M) (hr : graphAt L r s) :
      ∃ (G : Set M) (hg : GroundGeneric P R G) (u v : hg.Extension ho.preorder),
        graphAt (hg.interpret ho.preorder f) (hg.embed ho r) u ∧
        graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) u v ∧
        groundFiberTarget (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
          (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
          (hg.interpret ho.preorder f) (hg.embed ho U) (hg.embed ho W) v := by
    have hrS := (h.preorder.2.1 _ _ hr).1
    obtain ⟨a,ha,hra,_⟩ := h.projection.graph.2 r hrS
    obtain ⟨G,haG,hg⟩ := exists_groundGeneric ho.preorder ha
    obtain ⟨v,hv,hv'⟩ := ht G hg (hg.upward haG (h.projection.mono hra hsp hr))
    obtain ⟨y,hy,_⟩ := h.graph.entry hrS
    let z : GroundName P := ⟨y,h.name _ _ hy⟩
    have hu := (hact.at_label (s := r) (v := hg.interpret ho.preorder z) hg).mpr
      ⟨⟨a,haG,hra⟩,z,hy,rfl⟩
    exact ⟨G,hg,_,v,hu,h.compare_active hact hg hr hu hv,hv'⟩
  refine ⟨s,hsp,?_,?_⟩
  · intro D hdu hd r hr
    obtain ⟨G,hg,u,v,hu,huv,_,hmaster⟩ := refine_point r hr
    let _ := hg.zfc ho
    obtain ⟨E,he,_⟩ := ground_fiber_image (h.member hact hg) (hg.embed ho D)
    have hdB : isSubset D B := fun _ e => hsB _ (hd.1 _ e)
    obtain ⟨d,hdU,hdD,y,hdy,hcomp⟩ := hmaster _ ((hg.embed_mem ho D U).mpr hdu)
      ((hg.embed_subset ho D B).mpr hdB) E he (h.dense_image hact hg hd he) _ huv
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho d U).mp hdU
    exact ⟨x,hx,(hg.embed_mem ho x D).mp hdD,h.compatible hact hg hu hdy hcomp⟩
  · intro r hr
    obtain ⟨G,hg,u,v,hu,huv,⟨d,hdW,y,hdy,hvy⟩,_⟩ := refine_point r hr
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho d W).mp hdW
    have hz := h.order.interpreted ho hg
    exact ⟨x,hx,h.compatible hact hg hu hdy
      ⟨u,hz.1 _ ((hz.2.1 _ _ huv).1),hz.2.2.1 _ _ _ huv hvy⟩⟩

end groundTwoStep
end Michael.Internal
