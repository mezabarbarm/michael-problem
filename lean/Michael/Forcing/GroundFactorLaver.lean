module

public import Michael.Forcing.GroundFactorGeneric
public import Michael.Forcing.GroundRelativeLaverTests

/-!
# Laver capture in the actual quotient

The old decision table can be used without renaming any labels.
Its restriction to the quotient is dense there, and the possible labels
there are exactly the active labels.  In particular finite rows are only
required after evaluation in the given prefix extension.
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

variable {B W w i y : M}

namespace GroundFactor
variable (f : GroundFactor hg ho π S L Q Z)
include f

theorem decision_iff :
    groundDecision Z (hg.embed ho s) (hg.embed ho B) (hg.embed ho W)
      (hg.embed ho i) (hg.embed ho d) (hg.embed ho y) ↔
      belongs (hg.embed ho d) Q ∧ groundDecision L s B W i d y := by
  constructor
  · rintro ⟨hds,hy,hd⟩
    exact ⟨(f.preorder.2.1 _ _ hds).1,f.down hds,(hg.embed_mem ho _ _).mp hy,
      (hg.embed_atomLookup ho _ _ _ _).mp hd⟩
  · rintro ⟨hd,hds,hy,h⟩
    exact ⟨f.up hd hds,(hg.embed_mem ho _ _).mpr hy,
      (hg.embed_atomLookup ho _ _ _ _).mpr h⟩

theorem table (ht : groundDecisionTable L s w B W) :
    groundDecisionTable Z (hg.embed ho s) (hg.embed ho w) (hg.embed ho B) (hg.embed ho W) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hj
  constructor
  · rintro u v u' v' h1 h2 ⟨e,heu,heu'⟩
    obtain ⟨d,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ h1.1).1
    obtain ⟨d',_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ h2.1).1
    obtain ⟨r,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ heu).1
    obtain ⟨y,_,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp h1.2.1
    obtain ⟨y',_,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp h2.2.1
    exact congrArg _ ((ht i hi).1 d y d' y' (f.decision_iff.mp h1).2
      (f.decision_iff.mp h2).2 ⟨r,f.down heu,f.down heu'⟩)
  · intro u hu
    obtain ⟨d,p,hdp,hp,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hu).1
    obtain ⟨D,hD,_⟩ := ground_decision_test S L s B W i
    obtain ⟨r,a,hrD,hrd,hra,ha⟩ := f.projection.dense_in_fiber f.order ho.preorder
      (hD.dense f.order (ht i hi)) hg hdp hp
    have hc : groundCompatible L r s :=
      ⟨r,f.order.1 r (f.order.2.1 _ _ hrd).1,f.order.2.2 _ _ _ hrd (f.down hu)⟩
    obtain ⟨y,hr⟩ := ((hD _).mp hrD).2.resolve_left (fun h => h hc)
    have hact := f.active.mpr ⟨a,ha,hra⟩
    exact ⟨_,_,f.up hact hrd,f.decision_iff.mpr ⟨hact,hr⟩⟩

theorem finite_iff :
    groundFiniteRows Z (hg.embed ho s) (hg.embed ho w) (hg.embed ho B) (hg.embed ho W) ↔
      groundActiveFinite hg ho π L s w B W := by
  let _ := hg.zfc ho
  constructor
  · intro h i hi
    obtain ⟨D,hD,_⟩ := ground_possibilities Z (hg.embed ho s) (hg.embed ho B)
      (hg.embed ho W) (hg.embed ho i)
    exact ⟨D,h _ ((hg.embed_mem ho _ _).mpr hi) D hD,fun d p y hdp hp hd =>
      (hD _).mpr ⟨_,f.decision_iff.mpr ⟨f.active.mpr ⟨p,hp,hdp⟩,hd⟩⟩⟩
  · intro h j hj E hE
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hj
    obtain ⟨D,hD,hcov⟩ := h i hi
    apply hD.of_subset
    intro y hy
    obtain ⟨u,hu⟩ := (hE y).mp hy
    obtain ⟨d,a,hda,ha,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hu.1).1
    obtain ⟨z,_,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hu.2.1
    exact hcov d a z hda ha (f.decision_iff.mp hu).2

/-- A *local* slalom.  The projection of r belongs to G but need not
equal the projection of s. -/
theorem local_slalom (hs : belongs (hg.embed ho s) Q)
    (ht : groundDecisionTable L s w B W) (hfin : groundActiveFinite hg ho π L s w B W)
    {g : hg.Extension ho.preorder} (hw : groundWidth (hg.embed ho w) g)
    (hl : groundLaver Q Z (hg.embed ho w)) :
    ∃ r p, graphAt L r s ∧ graphAt π r p ∧ p ∈ G ∧
      ∃ Y, groundSlalom (hg.embed ho w) g Y ∧
        ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ G → groundDecision L r B W i d y →
          ∀ D, graphAt Y (hg.embed ho i) D → belongs (hg.embed ho y) D := by
  let _ := hg.zfc ho
  obtain ⟨u,Y,hus,hY,hrows⟩ := hl.slalom hs (f.table ht) (f.finite_iff.mpr hfin) hw
  obtain ⟨r,p,hrp,hp,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hus).1
  refine ⟨r,p,f.down hus,hrp,hp,Y,hY,?_⟩
  intro i _ d a y hda ha hd D hD
  exact (hrows _ _ hD _).mpr ⟨_,f.decision_iff.mpr ⟨f.active.mpr ⟨a,ha,hda⟩,hd⟩⟩

end GroundFactor
end Michael.Internal
