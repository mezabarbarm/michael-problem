module

public import Michael.Forcing.GroundTailFactorData

/-! # Transfer Laver from the direct presentation to the iterated one

Only traces on old products are transferred. The table and the width
may be new. The row comparison is by equality with the image of the
same old *finite* set, not by external counting.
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


variable [N ⊨ ZFC.theory] [D ⊨ ZFC.theory]
variable {act : M → Prop} {Q Z : N} {Q' Z' : D}


theorem GroundTailTrace.transfer (tr : GroundTailTrace e a) (h : GroundTailCheck e w)
    (k : GroundTailCheck a w) (p : GroundTailPresentation e S L act Q Z)
    (q : GroundTailPresentation a S L act Q' Z') (hl : groundLaver Q' Z' (a w)) :
    groundLaver Q Z (e w) := by
  apply groundDigitLaver.full _ p.order h.omega
  intro z hz W ht hfin g hg
  obtain ⟨s,hs,rfl⟩ := (p.carrier _).mp hz
  obtain ⟨V,hV⟩ := tr.decisions h k p q W
  obtain ⟨g',hg',he⟩ := tr.width h k hg
  have ht' : groundDecisionTable Z' (a s) (a w) (a w) V := by
    intro i hi
    obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
    have row := ht _ ((h.mem _ _).mpr hi0)
    constructor
    · rintro d y r t hd hr ⟨u,hud,hur⟩
      obtain ⟨d,hd',rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hd.1).1
      obtain ⟨r,hr',rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hr.1).1
      obtain ⟨u,_,rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hud).1
      obtain ⟨y,hy,rfl⟩ := (k.members _ _).mp hd.2.1
      obtain ⟨t,ht0,rfl⟩ := (k.members _ _).mp hr.2.1
      exact congrArg a (h.inj (row.1 _ _ _ _ ((hV s i d y hi0 hd' hy).mpr hd)
        ((hV s i r t hi0 hr' ht0).mpr hr) ⟨e u,(p.comp q _ _).mpr hud,(p.comp q _ _).mpr hur⟩))
    · intro r hrs
      obtain ⟨r,_,rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hrs).1
      obtain ⟨d,y,hdr,hd⟩ := row.2 _ ((p.comp q _ _).mpr hrs)
      obtain ⟨d,hd',rfl⟩ := (p.carrier _).mp (p.order.2.1 _ _ hdr).1
      obtain ⟨y,hy,rfl⟩ := (h.members _ _).mp hd.2.1
      exact ⟨_,_,(p.comp q _ _).mp hdr,(hV s i d y hi0 hd' hy).mp hd⟩
  have matchRows (r i : M) (hrs : graphAt Z (e r) (e s)) (hi : belongs i w)
      (X Y) (hX : groundPossibilities Z (e r) (e w) W (e i) X)
      (hY : groundPossibilities Z' (a r) (a w) V (a i) Y) :
      ∃ E, groundFinite E w ∧ X = e E ∧ Y = a E := by
    obtain ⟨F,hF,_⟩ := ground_possibilities Z (e s) (e w) W (e i)
    have hf := (hfin _ ((h.mem _ _).mpr hi) F hF).of_subset (hX.mono p.order hrs hF)
    obtain ⟨E,rfl,hE,hEw⟩ := h.oldFin hf hX.subset
    refine ⟨E,hE,rfl,?_⟩
    apply extensionality
    intro y
    constructor
    · intro hy
      obtain ⟨d,hd⟩ := (hY _).mp hy
      obtain ⟨d,hd',rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hd.1).1
      obtain ⟨y,hy0,rfl⟩ := (k.members _ _).mp hd.2.1
      exact (k.mem _ _).mpr ((h.mem _ _).mp ((hX _).mpr ⟨_,(hV r i d y hi hd' hy0).mpr hd⟩))
    · intro hy
      obtain ⟨y,hy0,rfl⟩ := (k.members _ _).mp hy
      obtain ⟨d,hd⟩ := (hX _).mp ((h.mem _ _).mpr hy0)
      obtain ⟨d,hd',rfl⟩ := (p.carrier _).mp (p.order.2.1 _ _ hd.1).1
      exact (hY _).mpr ⟨_,(hV r i d y hi hd' (hEw _ hy0)).mp hd⟩
  obtain ⟨u,hus,hu⟩ := hl _ ((q.mem k _).mpr hs) _ _ ht' (by
    intro i hi Y hY
    obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
    obtain ⟨X,hX,_⟩ := ground_possibilities Z (e s) (e w) W (e i)
    obtain ⟨E,hE,_,rfl⟩ := matchRows s i (p.order.1 _ hz) hi0 X Y hX hY
    exact k.pushFin hE) g' hg'
  obtain ⟨r,_,rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ hus).1
  have hrs := (p.comp q _ _).mpr hus
  refine ⟨e r,hrs,?_⟩
  intro i hi d hd X hX
  obtain ⟨i,hi0,rfl⟩ := (h.members _ _).mp hi
  obtain ⟨d,hd0,rfl⟩ := (h.members _ _).mp (hg.1.value hi hd)
  obtain ⟨Y,hY,_⟩ := ground_possibilities Z' (a r) (a w) V (a i)
  obtain ⟨E,hE,rfl,rfl⟩ := matchRows r i hrs hi0 X Y hX hY
  exact h.pushEmb (k.pullEmb hE (groundFinite.omega_member hd0)
    (hu _ ((k.mem _ _).mpr hi0) _ ((he i hi0 d hd0).mp hd) _ hY))

end Michael.Internal
