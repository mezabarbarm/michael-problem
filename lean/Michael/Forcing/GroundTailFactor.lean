module

public import Michael.Forcing.GroundFactorGeneric
public import Michael.Forcing.GroundClimb

/-!
# Projection inside an actual quotient

For three layers i ≤ j ≤ k, the map Pk/Gi → Pj/Gi is exactly the
restriction of the old projection.  It is constructed by internal
separation, without recomputation of countable supports in M[Gi].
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

variable {T U τ σ w : M} {A B ρ : hg.Extension ho.preorder}


structure GroundTailFactor (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (τ : M) (A B Q Z ρ : hg.Extension ho.preorder) : Prop where
  projection : GroundProjection ρ A B Q Z
  read : ∀ u v, graphAt ρ u v ↔ belongs u A ∧ graphAt (hg.embed ho τ) u v

theorem GroundFactor.tail (f : GroundFactor hg ho π S L Q Z)
    (k : GroundFactor hg ho σ T U A B) (h : GroundProjection τ T U S L)
    (he : ∀ x y p, graphAt τ x y → graphAt π y p → graphAt σ x p) :
    ∃ ρ, GroundTailFactor hg ho τ A B Q Z ρ := by
  let _ := hg.zfc ho
  have short (x y : M) (hx : belongs (hg.embed ho x) A) (hxy : graphAt τ x y) :
      belongs (hg.embed ho y) Q := by
    obtain ⟨p,hp,hxp⟩ := k.active.mp hx
    obtain ⟨q,_,hyq,_⟩ := f.projection.graph.2 y
      (h.graph.value ((show functionOn τ T from ⟨S,h.graph⟩).domain hxy) hxy)
    have e := (show functionOn σ T from ⟨P,k.projection.graph⟩).single hxp (he x y q hxy hyq)
    exact f.active.mpr ⟨q,e ▸ hp,hyq⟩
  have long (x y : M) (hy : belongs (hg.embed ho y) Q) (hxy : graphAt τ x y) :
      belongs (hg.embed ho x) A := by
    obtain ⟨p,hp,hyp⟩ := f.active.mp hy
    exact k.active.mpr ⟨p,hp,he x y p hxy hyp⟩
  obtain ⟨ρ,hρ,hread⟩ := ground_definable_function A Q (graphAtF 0 1 2) ![hg.embed ho τ]
    (graphAt (hg.embed ho τ)) (fun _ _ => realize_graphAt _ _ _ _ _) (by
      intro u hu
      obtain ⟨x,_,hxp,_,rfl⟩ := (k.carrier _).mp hu
      obtain ⟨y,_,hy,hy'⟩ := (hg.embed_function ho h.graph).2 _
        ((hg.embed_mem ho _ _).mpr ((show functionOn σ T from ⟨P,k.projection.graph⟩).domain hxp))
      exact ⟨y,hy,hy'⟩) (by
      intro u hu v hv
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp hv
      exact short x y hu hxy)
  have read (u v) : graphAt ρ u v ↔ belongs u A ∧ graphAt (hg.embed ho τ) u v := by
    refine ⟨fun huv => ?_,fun ⟨hu,hv⟩ => (hread u hu v).mpr hv⟩
    have hu := (show functionOn ρ A from ⟨Q,hρ⟩).domain huv
    exact ⟨hu,(hread u hu v).mp huv⟩
  refine ⟨ρ,⟨hρ,?_,?_,?_⟩,read⟩
  · intro u v a d hua hvd huv
    obtain ⟨hu,ha⟩ := (read _ _).mp hua
    obtain ⟨_,hd⟩ := (read _ _).mp hvd
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ha
    obtain ⟨x',y',hxy',rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp hd
    exact f.up (short x y hu hxy) (h.mono hxy hxy' (k.down huv))
  · intro u a d hua hda
    obtain ⟨_,ha⟩ := (read _ _).mp hua
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ha
    have hd := (f.preorder.2.1 _ _ hda).1
    obtain ⟨z,_,_,_,rfl⟩ := (f.carrier d).mp hd
    obtain ⟨r,hrx,hrz⟩ := h.lift hxy (f.down hda)
    have hr := long r z hd hrz
    exact ⟨_,k.up hr hrx,(read _ _).mpr ⟨hr,(hg.embed_graph ho _ _ _).mpr hrz⟩⟩
  · intro u a d hua had
    obtain ⟨hu,ha⟩ := (read _ _).mp hua
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ha
    have hd := (f.preorder.2.1 _ _ had).2
    obtain ⟨z,_,_,_,rfl⟩ := (f.carrier d).mp hd
    obtain ⟨r,hxr,hrz⟩ := h.above hxy (f.down had)
    exact ⟨_,k.up hu hxr,(read _ _).mpr ⟨long r z hd hrz,(hg.embed_graph ho _ _ _).mpr hrz⟩⟩

theorem GroundFactor.tail_history {i j k C : M} (f : GroundFactor hg ho π S L Q Z)
    (z : GroundFactor hg ho σ T U A B) (h : GroundProjection τ T U S L)
    (hT : groundHistories T k C w) (hπ : groundHistoryProjection π S P i)
    (hσ : groundHistoryProjection σ T P i) (hτ : groundHistoryProjection τ T S j) :
    ∃ ρ, GroundTailFactor hg ho τ A B Q Z ρ :=
  f.tail z h fun _ _ _ ht hp => hσ.compose_at hT hτ hπ ht hp

end Michael.Internal
