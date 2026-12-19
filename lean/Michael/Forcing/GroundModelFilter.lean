module

public import Michael.Forcing.GroundModelEmbedding
public import Michael.Forcing.GroundModelBasic
public import Michael.Forcing.GroundModelFoundation

/-!
# The actual generic is a set of the quotient

An internal name has the entries (check p,p) for p in P. Its value
contains exactly the checked images of the conditions in the chosen
generic. All elements of the interpreted order and all witnesses to
meeting ground dense sets are handled by this same embedding.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}

/-- The canonical name for the generic belongs to the ground. -/
theorem forcingOrder.generic_name (ho : forcingOrder P R t) :
    ∃ a, groundName P a ∧ ∀ z s, graphAt a z s ↔ belongs s P ∧ checkedName P t s z := by
  obtain ⟨U,hP,hu⟩ := (ho.checked P).is_name
  obtain ⟨a,ha,h⟩ := ground_relation_name hu (checkedNameF 0 1 3 2) ![P,t]
  refine ⟨a,ha,fun z s => ?_⟩
  rw [h,realize_checkedName]
  refine ⟨And.right,fun hs => ⟨?_,hs⟩⟩
  obtain ⟨w,hw,he⟩ := (ho.checked P).child hs.1
  exact (hw.unique hs.2) ▸ hu.child_mem hP he

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_doubleton (d x y : M) :
    doubleton (hg.embed ho d) (hg.embed ho x) (hg.embed ho y) ↔ doubleton d x y := by
  constructor
  · intro h z
    have he := h (hg.embed ho z)
    rw [hg.embed_mem, (hg.embed_injective ho).eq_iff, (hg.embed_injective ho).eq_iff] at he
    exact he
  · intro h u
    constructor
    · intro hu
      obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho u d).mp hu
      exact ((h z).mp hz).imp (congrArg _) (congrArg _)
    · rintro (rfl | rfl)
      · exact (hg.embed_mem ho x d).mpr ((h x).mpr (.inl rfl))
      · exact (hg.embed_mem ho y d).mpr ((h y).mpr (.inr rfl))

theorem embed_pair (d x y : M) :
    pairCode (hg.embed ho d) (hg.embed ho x) (hg.embed ho y) ↔ pairCode d x y := by
  constructor
  · intro h z
    have he := h (hg.embed ho z)
    rw [hg.embed_mem,singleton_iff,hg.embed_doubleton,hg.embed_doubleton,← singleton_iff] at he
    exact he
  · intro h u
    constructor
    · intro hu
      obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho u d).mp hu
      rw [singleton_iff,hg.embed_doubleton,hg.embed_doubleton,← singleton_iff]
      exact (h z).mp hz
    · have aux (v : M) (hv : doubleton u (hg.embed ho x) (hg.embed ho v))
          (he : ∀ z, doubleton z x v → belongs z d) : belongs u (hg.embed ho d) := by
        obtain ⟨z,hz⟩ := doubleton_exists x v
        have hz' := (hg.embed_doubleton ho z x v).mpr hz
        have e : u = hg.embed ho z := hg.extensional ho.preorder fun w =>
          (hv w).trans (hz' w).symm
        exact (hg.belongs_embed_iff ho u d).mpr ⟨z,he z hz,e⟩
      rintro (hs | hd)
      · exact aux x (singleton_iff.mp hs) (fun z h' => (h z).mpr (.inl (singleton_iff.mpr h')))
      · exact aux y hd (fun z h' => (h z).mpr (.inr h'))

theorem embed_graph (f x y : M) :
    graphAt (hg.embed ho f) (hg.embed ho x) (hg.embed ho y) ↔ graphAt f x y := by
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨d,hd,rfl⟩ := (hg.belongs_embed_iff ho u f).mp hu
    exact ⟨d,hd,(hg.embed_pair ho d x y).mp hp⟩
  · rintro ⟨d,hd,hp⟩
    exact ⟨_,(hg.embed_mem ho d f).mpr hd,(hg.embed_pair ho d x y).mpr hp⟩

theorem graph_embed_iff (f : M) (u v : hg.Extension ho.preorder) :
    graphAt (hg.embed ho f) u v ↔ ∃ x y, graphAt f x y ∧ u = hg.embed ho x ∧ v = hg.embed ho y := by
  constructor
  · rintro ⟨a,ha,hp⟩
    obtain ⟨d,hd,rfl⟩ := (hg.belongs_embed_iff ho a f).mp ha
    obtain ⟨b,hb⟩ := hg.pair_set ho.preorder ho u v
    obtain ⟨B,_,rfl⟩ := (hg.belongs_embed_iff ho b d).mp ((hp b).mpr (.inr hb))
    obtain ⟨x,_,rfl⟩ := (hg.belongs_embed_iff ho u B).mp ((hb u).mpr (.inl rfl))
    obtain ⟨y,_,rfl⟩ := (hg.belongs_embed_iff ho v B).mp ((hb v).mpr (.inr rfl))
    exact ⟨x,y,⟨d,hd,(hg.embed_pair ho d x y).mp hp⟩,rfl,rfl⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact (hg.embed_graph ho f x y).mpr h

theorem embed_order : forcingOrder (hg.embed ho P) (hg.embed ho R) (hg.embed ho t) := by
  refine ⟨?_,?_,?_,(hg.embed_mem ho t P).mpr ho.2.2.2.1,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u P).mp hu
    exact (hg.embed_graph ho R x x).mpr (ho.1 x hx)
  · intro u v huv
    obtain ⟨x,y,h,rfl,rfl⟩ := (hg.graph_embed_iff ho R u v).mp huv
    exact ⟨(hg.embed_mem ho x P).mpr (ho.2.1 x y h).1,
      (hg.embed_mem ho y P).mpr (ho.2.1 x y h).2⟩
  · intro u v w huv hvw
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho R u v).mp huv
    obtain ⟨b,z,hbz,he,rfl⟩ := (hg.graph_embed_iff ho R _ w).mp hvw
    obtain rfl := hg.embed_injective ho he
    exact (hg.embed_graph ho R x z).mpr (ho.2.2.1 _ _ _ hxy hbz)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u P).mp hu
    exact (hg.embed_graph ho R x t).mpr (ho.2.2.2.2 x hx)

/-- Exact membership in the interpretation of the canonical name. -/
theorem generic_value :
    ∃ H : hg.Extension ho.preorder, ∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p := by
  obtain ⟨a,ha,h⟩ := ho.generic_name
  refine ⟨hg.interpret ho.preorder ⟨a,ha⟩,fun u => ?_⟩
  rw [hg.belongs_iff_entry ho.preorder]
  constructor
  · rintro ⟨s,hs,z,hz,rfl⟩
    have hc := ((h z s).mp hz).2
    exact ⟨s,hs,(hg.checked_eq ho hc (ho.checked s)).mpr rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,_,(h _ _).mpr ⟨hg.domain hp,ho.checked p⟩,rfl⟩

/-- The generic is an internal filter on the embedded order. Every
meeting witness is the image of a condition of the actual filter. -/
theorem generic_filter :
    ∃ H : hg.Extension ho.preorder,
      (∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p) ∧
      filterOn (hg.embed ho P) (hg.embed ho R) H ∧
      ∀ D, groundDense P R D → ∃ p ∈ G,
        belongs (hg.embed ho p) H ∧ belongs (hg.embed ho p) (hg.embed ho D) := by
  obtain ⟨H,hH⟩ := hg.generic_value ho
  refine ⟨H,hH,⟨?_,?_,?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := (hH u).mp hu
    exact (hg.embed_mem ho p P).mpr (hg.domain hp)
  · exact ⟨_,(hH _).mpr ⟨t,hg.top_mem ho,rfl⟩⟩
  · intro u v hu huv
    obtain ⟨p,hp,rfl⟩ := (hH u).mp hu
    obtain ⟨x,y,hxy,he,rfl⟩ := (hg.graph_embed_iff ho R _ v).mp huv
    obtain rfl := hg.embed_injective ho he
    exact (hH _).mpr ⟨y,hg.upward hp hxy,rfl⟩
  · intro u v hu hv
    obtain ⟨p,hp,rfl⟩ := (hH u).mp hu
    obtain ⟨q,hq,rfl⟩ := (hH v).mp hv
    obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
    exact ⟨_,(hH _).mpr ⟨r,hr,rfl⟩,(hg.embed_graph ho R r p).mpr hrp,
      (hg.embed_graph ho R r q).mpr hrq⟩
  · intro D hd
    obtain ⟨p,hp,hpD⟩ := hg.meet D hd
    exact ⟨p,hp,(hH _).mpr ⟨p,hp,rfl⟩,(hg.embed_mem ho p D).mpr hpD⟩

end GroundGeneric
end Michael.Internal
