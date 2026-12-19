module

public import Michael.Forcing.GroundTailFactorTrace
public import Michael.Forcing.GroundTailFactorDigits

/-!
# Comparing two presentations of old data

The fields below are consequences of a generic embedding.  They hold
for compositions, including finite subsets of old sets when the ground
has nonstandard natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

variable {N D : Type u} [language.Structure N] [language.Structure D]
variable {e : M → N} {a : M → D} {w S L : M}

structure GroundTailCheck (e : M → N) (w : M) : Prop where
  inj : Function.Injective e
  mem : ∀ x y, belongs (e x) (e y) ↔ belongs x y
  members : ∀ u X, belongs u (e X) ↔ ∃ x, belongs x X ∧ u = e x
  pair : ∀ z x y, pairCode (e z) (e x) (e y) ↔ pairCode z x y
  omega : omegaSet (e w)
  pushFin : ∀ {A}, groundFinite A w → groundFinite (e A) (e w)
  oldFin : ∀ {Y A}, groundFinite Y (e w) → isSubset Y (e A) →
    ∃ X, Y = e X ∧ groundFinite X w ∧ isSubset X A
  pushEmb : ∀ {A B}, embeds A B → embeds (e A) (e B)
  pullEmb : ∀ {A B}, groundFinite A w → groundFinite B w → embeds (e A) (e B) → embeds A B

theorem GroundGeneric.tail_check {P R b : M} {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (hw : omegaSet w) : GroundTailCheck (hg.embed ho) w :=
  ⟨hg.embed_injective ho,hg.embed_mem ho,hg.belongs_embed_iff ho,hg.embed_pair ho,
    hg.embed_omega ho hw,hg.embed_finite ho,hg.finite_subset_old ho hw,hg.embed_embeds ho,
    hg.reflect_finite_embeds ho hw⟩

theorem GroundTailCheck.comp [N ⊨ ZFC.theory] {d : N → D}
    (h : GroundTailCheck e w) (k : GroundTailCheck d (e w)) :
    GroundTailCheck (d ∘ e) w := by
  refine ⟨k.inj.comp h.inj,fun x y => (k.mem _ _).trans (h.mem x y),?_,
    fun z x y => (k.pair _ _ _).trans (h.pair z x y),k.omega,fun ha => k.pushFin (h.pushFin ha),
    ?_,fun he => k.pushEmb (h.pushEmb he),fun ha hb he =>
      h.pullEmb ha hb (k.pullEmb (h.pushFin ha) (h.pushFin hb) he)⟩
  · intro u X
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := (k.members _ _).mp hu
      obtain ⟨x,hx,rfl⟩ := (h.members _ _).mp hv
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (k.mem _ _).mpr ((h.mem _ _).mpr hx)
  · intro Y A hY hs
    obtain ⟨V,rfl,hV,hva⟩ := k.oldFin hY hs
    obtain ⟨X,rfl,hX,hx⟩ := h.oldFin hV hva
    exact ⟨X,rfl,hX,hx⟩

theorem GroundTailCheck.subset (h : GroundTailCheck e w) (x y : M) :
    isSubset (e x) (e y) ↔ isSubset x y := by
  refine ⟨fun hx z hz => (h.mem _ _).mp (hx _ ((h.mem _ _).mpr hz)),?_⟩
  intro hs u hu
  obtain ⟨z,hz,rfl⟩ := (h.members _ _).mp hu
  exact (h.mem _ _).mpr (hs z hz)

theorem GroundTailCheck.empty (h : GroundTailCheck e w) (x : M) :
    isEmptySet (e x) ↔ isEmptySet x := by
  refine ⟨fun hx z hz => hx _ ((h.mem _ _).mpr hz),?_⟩
  intro hs u hu
  obtain ⟨z,hz,_⟩ := (h.members _ _).mp hu
  exact hs z hz

/-- The carrier is an externally described subset of the images of
old conditions; the relation is exactly the old order restricted to it. -/
structure GroundTailPresentation (e : M → N) (S L : M) (act : M → Prop) (Q Z : N) : Prop where
  sub : ∀ x, act x → belongs x S
  carrier : ∀ u, belongs u Q ↔ ∃ x, act x ∧ u = e x
  order : preorderOn Q Z
  rel : ∀ x y, graphAt Z (e x) (e y) ↔ act x ∧ act y ∧ graphAt L x y

variable {act : M → Prop} {Q Z : N}

theorem GroundTailPresentation.mem (p : GroundTailPresentation e S L act Q Z)
    (h : GroundTailCheck e w) (x : M) : belongs (e x) Q ↔ act x := by
  refine (p.carrier _).trans ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (h.inj he).symm ▸ hy

theorem GroundTailPresentation.comp (p : GroundTailPresentation e S L act Q Z)
    {Q' Z' : D} (q : GroundTailPresentation a S L act Q' Z') (x y : M) :
    graphAt Z (e x) (e y) ↔ graphAt Z' (a x) (a y) :=
  (p.rel x y).trans (q.rel x y).symm

theorem GroundFactor.presentation {P R b π : M} {G : Set M} {hg : GroundGeneric P R G}
    {ho : forcingOrder P R b} {A B : hg.Extension ho.preorder}
    (f : GroundFactor hg ho π S L A B) :
    GroundTailPresentation (hg.embed ho) S L (fun s => ∃ p ∈ G, graphAt π s p) A B := by
  refine ⟨?_,?_,f.preorder,?_⟩
  · rintro x ⟨p,_,hxp⟩
    exact (show functionOn π S from ⟨P,f.projection.graph⟩).domain hxp
  · intro u
    exact (f.carrier u).trans ⟨fun ⟨x,p,hxp,hp,he⟩ => ⟨x,⟨p,hp,hxp⟩,he⟩,
      fun ⟨x,⟨p,hp,hxp⟩,he⟩ => ⟨x,p,hxp,hp,he⟩⟩
  · intro x y
    rw [f.rel,f.active,f.active,hg.embed_graph]

end Michael.Internal
