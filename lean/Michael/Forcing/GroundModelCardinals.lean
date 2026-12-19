module

public import Michael.Forcing.GroundModelFilter
public import Michael.Forcing.GroundModelOrdinals
public import Michael.Forcing.GroundModelConclusion

/-!
# Exact preservation of the cardinals

Every old surjection remains a surjection on the embedded sets, so no old
noncardinal ordinal can become a cardinal. Combined with the absence of
new ordinals, this proves that preservation of each old cardinal suffices
for equality of the two classes of cardinals via the canonical embedding.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_function {f X Y : M} (hf : functionGraph f X Y) :
    functionGraph (hg.embed ho f) (hg.embed ho X) (hg.embed ho Y) := by
  constructor
  · intro u hu
    obtain ⟨d,hd,rfl⟩ := (hg.belongs_embed_iff ho u f).mp hu
    obtain ⟨x,hx,y,hy,hp⟩ := hf.1 d hd
    exact ⟨_,(hg.embed_mem ho x X).mpr hx,_,(hg.embed_mem ho y Y).mpr hy,
      (hg.embed_pair ho d x y).mpr hp⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u X).mp hu
    obtain ⟨y,hy,hxy,huniq⟩ := hf.2 x hx
    refine ⟨_,(hg.embed_mem ho y Y).mpr hy,(hg.embed_graph ho f x y).mpr hxy,?_⟩
    intro v hv
    obtain ⟨a,b,hab,he,rfl⟩ := (hg.graph_embed_iff ho f _ v).mp hv
    obtain rfl := hg.embed_injective ho he
    exact congrArg (hg.embed ho) (huniq b hab)

theorem embed_surjective {f X Y : M} (hf : surjectiveGraph f X Y) :
    surjectiveGraph (hg.embed ho f) (hg.embed ho X) (hg.embed ho Y) := by
  refine ⟨hg.embed_function ho hf.1,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho v Y).mp hv
  obtain ⟨x,hx,hxy⟩ := hf.2 y hy
  exact ⟨_,(hg.embed_mem ho x X).mpr hx,(hg.embed_graph ho f x y).mpr hxy⟩

theorem reflect_cardinal (κ : M) (h : cardinalSet (hg.embed ho κ)) : cardinalSet κ :=
  ⟨(hg.embed_ordinal ho κ).mp h.1, fun x hx _ hf =>
    h.2 _ ((hg.embed_mem ho x κ).mpr hx) _ (hg.embed_surjective ho hf)⟩

theorem same_cardinals (h : groundConclusion P R t) (K : hg.Extension ho.preorder) :
    cardinalSet K ↔ ∃ κ : M, cardinalSet κ ∧ K = hg.embed ho κ := by
  constructor
  · intro hK
    obtain ⟨κ,_,rfl⟩ := hg.no_new_ordinals ho K hK.1
    exact ⟨κ,hg.reflect_cardinal ho κ hK,rfl⟩
  · rintro ⟨κ,hκ,rfl⟩
    exact (hg.of_groundConclusion ho h).2 κ hκ

end Michael.Internal.GroundGeneric
