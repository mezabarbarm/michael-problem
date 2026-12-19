module

public import Michael.Forcing.GroundRelativeLaverProjection
public import Michael.Forcing.GroundQuotientDense

/-!
# The internal quotient over an actual generic

No reinterpretation of the iteration or of countable supports is made
in the extension.  Conditions here are precisely the checks of active
old conditions, ordered by the restriction of the old order.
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

/-- A presentation of the actual quotient in the prefix extension. -/
structure GroundFactor (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (π S L : M) (Q Z : hg.Extension ho.preorder) : Prop where
  projection : GroundProjection π S L P R
  order : preorderOn S L
  carrier : ∀ u, belongs u Q ↔
    ∃ x p, graphAt π x p ∧ p ∈ G ∧ u = hg.embed ho x
  rel : ∀ u v, graphAt Z u v ↔ belongs u Q ∧ belongs v Q ∧ graphAt (hg.embed ho L) u v

theorem GroundProjection.factor (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) (hg : GroundGeneric P R G) (ho : forcingOrder P R b) :
    ∃ Q Z, GroundFactor hg ho π S L Q Z := by
  let _ := hg.zfc ho
  obtain ⟨U,hU⟩ := hg.generic_value ho
  obtain ⟨Q,hQ⟩ := ground_separate (hg.embed ho S)
    (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![hg.embed ho π,U]
  have hh (u : hg.Extension ho.preorder) :
      belongs u Q ↔ belongs u (hg.embed ho S) ∧
        ∃ v, graphAt (hg.embed ho π) u v ∧ belongs v U := by
    simp only [hQ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  obtain ⟨Z,hZ⟩ := ground_graph Q Q (graphAtF 0 1 2) ![hg.embed ho L]
  have hz (p : hg.Extension ho.preorder) : belongs p Z ↔
      ∃ u, belongs u Q ∧ ∃ v, belongs v Q ∧
        graphAt (hg.embed ho L) u v ∧ pairCode p u v := by
    simp only [hZ,realize_graphAt]
    rfl
  refine ⟨Q,Z,hπ,hl,?_,?_⟩
  · intro u
    rw [hh]
    constructor
    · rintro ⟨hu,v,huv,hv⟩
      obtain ⟨x,_,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hu
      obtain ⟨p,hp,rfl⟩ := (hU _).mp hv
      exact ⟨x,p,(hg.embed_graph ho _ _ _).mp huv,hp,rfl⟩
    · rintro ⟨x,p,hxp,hp,rfl⟩
      have hx := (show functionOn π S from ⟨P,hπ.graph⟩).domain hxp
      exact ⟨(hg.embed_mem ho _ _).mpr hx,_,(hg.embed_graph ho _ _ _).mpr hxp,
        (hU _).mpr ⟨_,hp,rfl⟩⟩
  · intro u v
    constructor
    · rintro ⟨p,hp,hpair⟩
      obtain ⟨x,hx,y,hy,hxy,he⟩ := (hz p).mp hp
      obtain ⟨rfl,rfl⟩ := hpair.inj he
      exact ⟨hx,hy,hxy⟩
    · rintro ⟨hu,hv,h⟩
      obtain ⟨p,hp⟩ := pairCode_exists u v
      exact ⟨p,(hz p).mpr ⟨u,hu,v,hv,h,hp⟩,hp⟩

namespace GroundFactor

variable (f : GroundFactor hg ho π S L Q Z)
include f

theorem active :
    belongs (hg.embed ho s) Q ↔ ∃ a ∈ G, graphAt π s a := by
  rw [f.carrier]
  constructor
  · rintro ⟨d,p,hdp,hp,he⟩
    obtain rfl := hg.embed_injective ho he
    exact ⟨p,hp,hdp⟩
  · exact fun ⟨p,hp,hsp⟩ => ⟨s,p,hsp,hp,rfl⟩

theorem up (hs : belongs (hg.embed ho s) Q) (hsd : graphAt L s d) :
    graphAt Z (hg.embed ho s) (hg.embed ho d) := by
  obtain ⟨p,hp,hsp⟩ := f.active.mp hs
  obtain ⟨a,_,hda,_⟩ := f.projection.graph.2 d (f.order.2.1 _ _ hsd).2
  exact (f.rel _ _).mpr ⟨hs, f.active.mpr ⟨a,hg.upward hp (f.projection.mono hsp hda hsd),hda⟩,
    (hg.embed_graph ho _ _ _).mpr hsd⟩

theorem down (hv : graphAt Z (hg.embed ho s) (hg.embed ho d)) :
    graphAt L s d :=
  (hg.embed_graph ho _ _ _).mp ((f.rel _ _).mp hv).2.2

theorem preorder : preorderOn Q Z := by
  refine ⟨?_,fun _ _ h => ⟨((f.rel _ _).mp h).1,((f.rel _ _).mp h).2.1⟩,?_⟩
  · intro u hu
    obtain ⟨x,p,hxp,_,rfl⟩ := (f.carrier u).mp hu
    exact f.up hu (f.order.1 x ((show functionOn π S from ⟨P,f.projection.graph⟩).domain hxp))
  · intro u v w huv hvw
    obtain ⟨x,_,_,_,rfl⟩ := (f.carrier _).mp ((f.rel _ _).mp huv).1
    obtain ⟨y,_,_,_,rfl⟩ := (f.carrier _).mp ((f.rel _ _).mp huv).2.1
    obtain ⟨z,_,_,_,rfl⟩ := (f.carrier _).mp ((f.rel _ _).mp hvw).2.1
    exact f.up ((f.rel _ _).mp huv).1 (f.order.2.2 _ _ _ (f.down huv) (f.down hvw))

theorem forcing (hc : forcingOrder S L c) (honto : ∀ p, belongs p P → ∃ x, graphAt π x p) :
    forcingOrder Q Z (hg.embed ho c) := by
  obtain ⟨p,hp⟩ := hg.nonempty
  obtain ⟨x,hx⟩ := honto p (hg.domain hp)
  have hxc := hc.2.2.2.2 x ((show functionOn π S from ⟨P,f.projection.graph⟩).domain hx)
  have htop := f.up (f.active.mpr ⟨p,hp,hx⟩) hxc
  refine ⟨f.preorder.1,f.preorder.2.1,f.preorder.2.2,(f.preorder.2.1 _ _ htop).2,?_⟩
  intro u hu
  obtain ⟨y,a,hya,_,rfl⟩ := (f.carrier _).mp hu
  exact f.up hu (hc.2.2.2.2 y ((show functionOn π S from ⟨P,f.projection.graph⟩).domain hya))

end GroundFactor
end Michael.Internal
