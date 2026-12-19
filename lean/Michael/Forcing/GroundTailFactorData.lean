module

public import Michael.Forcing.GroundTailFactorCheck

/-! # Transport of width and decision data on old products -/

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


theorem GroundTailTrace.graph (tr : GroundTailTrace e a) (h : GroundTailCheck e w)
    (k : GroundTailCheck a w) (X Y : M) (W : N) :
    ∃ W', (∀ z, belongs z W' → ∃ x, belongs x (a X) ∧ ∃ y, belongs y (a Y) ∧ pairCode z x y) ∧
      ∀ x, belongs x X → ∀ y, belongs y Y →
        (graphAt W (e x) (e y) ↔ graphAt W' (a x) (a y)) := by
  obtain ⟨T,hT,_⟩ := ground_product X Y
  obtain ⟨W',hs,he⟩ := tr T W
  refine ⟨W',?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := (k.members _ _).mp (hs _ hz)
    obtain ⟨x,hx,y,hy,hp⟩ := (hT _).mp hu
    exact ⟨_,(k.mem _ _).mpr hx,_,(k.mem _ _).mpr hy,(k.pair _ _ _).mpr hp⟩
  · intro x hx y hy
    obtain ⟨z,hz⟩ := pairCode_exists x y
    rw [graphAt_iff ((h.pair _ _ _).mpr hz), graphAt_iff ((k.pair _ _ _).mpr hz)]
    exact he _ ((hT _).mpr ⟨x,hx,y,hy,hz⟩)

theorem GroundTailTrace.width (tr : GroundTailTrace e a) (h : GroundTailCheck e w)
    (k : GroundTailCheck a w) {g : N} (hg : groundWidth (e w) g) :
    ∃ g', groundWidth (a w) g' ∧ ∀ i, belongs i w → ∀ d, belongs d w →
      (graphAt g (e i) (e d) ↔ graphAt g' (a i) (a d)) := by
  obtain ⟨g',hs,he⟩ := tr.graph h k w w g
  have dom {u v} (hu : graphAt g' u v) : belongs u (a w) ∧ belongs v (a w) := by
    obtain ⟨z,hz,hp⟩ := hu
    obtain ⟨x,hx,y,hy,hp'⟩ := hs z hz
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact ⟨hx,hy⟩
  refine ⟨g',⟨⟨hs,?_⟩,?_,?_⟩,he⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := (k.members _ _).mp hu
    obtain ⟨d,hdo,hid,hdu⟩ := hg.1.2 _ ((h.mem _ _).mpr hi)
    obtain ⟨d,hd,rfl⟩ := (h.members _ _).mp hdo
    refine ⟨_,(k.mem _ _).mpr hd,(he i hi d hd).mp hid,?_⟩
    intro v hv
    obtain ⟨z,hz,rfl⟩ := (k.members _ _).mp (dom hv).2
    exact congrArg a (h.inj (hdu _ ((he i hi z hz).mpr hv)))
  · intro u v hv hem
    obtain ⟨hu,hv'⟩ := dom hv
    obtain ⟨i,hi,rfl⟩ := (k.members _ _).mp hu
    obtain ⟨d,hd,rfl⟩ := (k.members _ _).mp hv'
    exact hg.2.1 _ _ ((he i hi d hd).mpr hv) ((h.empty d).mpr ((k.empty d).mp hem))
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := (k.members _ _).mp hu
    obtain ⟨m,hmo,hb⟩ := hg.2.2 _ ((h.mem _ _).mpr hs)
    obtain ⟨m,hm,rfl⟩ := (h.members _ _).mp hmo
    refine ⟨_,(k.mem _ _).mpr hm,?_⟩
    intro v z hv hn
    obtain ⟨hv',hz⟩ := dom hv
    obtain ⟨i,hi,rfl⟩ := (k.members _ _).mp hv'
    obtain ⟨d,hd,rfl⟩ := (k.members _ _).mp hz
    exact (k.subset _ _).mpr ((h.subset _ _).mp
      (hb _ _ ((he i hi d hd).mpr hv) (fun h' => hn ((k.mem _ _).mpr ((h.mem _ _).mp h')))))

theorem GroundTailTrace.decisions (tr : GroundTailTrace e a) (h : GroundTailCheck e w)
    (k : GroundTailCheck a w) (p : GroundTailPresentation e S L act Q Z)
    (q : GroundTailPresentation a S L act Q' Z') (W : N) :
    ∃ V, ∀ r i d y, belongs i w → act d → belongs y w →
      (groundDecision Z (e r) (e w) W (e i) (e d) (e y) ↔
        groundDecision Z' (a r) (a w) V (a i) (a d) (a y)) := by
  obtain ⟨X,hX,_⟩ := ground_product w w
  obtain ⟨V,_,he⟩ := tr.graph h k S X W
  refine ⟨V,?_⟩
  intro r i d y hi hd hy
  obtain ⟨v,hv⟩ := pairCode_exists i y
  have h' := he d (p.sub _ hd) v ((hX _).mpr ⟨i,hi,y,hy,hv⟩)
  unfold groundDecision
  rw [p.comp q, h.mem,k.mem]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,hz'⟩
    obtain rfl := hz.unique ((h.pair _ _ _).mpr hv)
    exact ⟨_,(k.pair _ _ _).mpr hv,h'.mp hz'⟩
  · rintro ⟨z,hz,hz'⟩
    obtain rfl := hz.unique ((k.pair _ _ _).mpr hv)
    exact ⟨_,(h.pair _ _ _).mpr hv,h'.mpr hz'⟩

end Michael.Internal
