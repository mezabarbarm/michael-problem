module

public import Michael.Forcing.GroundTailFactorData

/-! # A quotient and its generic transferred between two presentations

Forward traces copy the carrier and order. Reverse traces are only needed
to pull back the dense sets; in particular no external dense set is used
in the genericity argument. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M N D : Type u} [language.Structure M] [language.Structure N] [language.Structure D]
  [M ⊨ ZFC.theory] [N ⊨ ZFC.theory] [D ⊨ ZFC.theory]
  {e : M → N} {a : M → D} {w S L t : M}
  {act : M → Prop} {Q Z : N} {Q' Z' : D} {H : Set M}

theorem GroundTailPresentation.copyOrder (p : GroundTailPresentation e S L act Q Z)
    (h : GroundTailCheck e w) (k : GroundTailCheck a w) (tr : GroundTailTrace e a)
    (ho : forcingOrder Q Z (e t)) :
    ∃ Q' Z', GroundTailPresentation a S L act Q' Z' ∧ forcingOrder Q' Z' (a t) := by
  obtain ⟨Y,hY,hc⟩ := tr S Q
  obtain ⟨R,hR,hr⟩ := tr.graph h k S S Z
  have car (u : D) : belongs u Y ↔ ∃ x, act x ∧ u = a x := by
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := (k.members _ _).mp (hY _ hu)
      exact ⟨x,(p.mem h x).mp ((hc x hx).mpr hu),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (hc x (p.sub x hx)).mp ((p.mem h x).mpr hx)
  have dom {u v : D} (hu : graphAt R u v) : belongs u (a S) ∧ belongs v (a S) := by
    obtain ⟨z,hz,hp⟩ := hu
    obtain ⟨x,hx,y,hy,hp'⟩ := hR z hz
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact ⟨hx,hy⟩
  have comp (x y : M) : graphAt Z (e x) (e y) ↔ graphAt R (a x) (a y) := by
    constructor
    · intro hxy
      obtain ⟨hx,hy,_⟩ := (p.rel x y).mp hxy
      exact (hr x (p.sub _ hx) y (p.sub _ hy)).mp hxy
    · intro hxy
      exact (hr x ((k.mem _ _).mp (dom hxy).1) y ((k.mem _ _).mp (dom hxy).2)).mpr hxy
  have rel (x y : M) : graphAt R (a x) (a y) ↔ act x ∧ act y ∧ graphAt L x y :=
    (comp x y).symm.trans (p.rel x y)
  have ord : forcingOrder Y R (a t) := by
    refine ⟨?_,?_,?_,(car _).mpr ⟨t,(p.mem h _).mp ho.2.2.2.1,rfl⟩,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := (car _).mp hu
      exact (comp x x).mp (ho.1 _ ((p.mem h x).mpr hx))
    · intro u v huv
      obtain ⟨x,_,rfl⟩ := (k.members _ _).mp (dom huv).1
      obtain ⟨y,_,rfl⟩ := (k.members _ _).mp (dom huv).2
      obtain ⟨hx,hy,_⟩ := (rel _ _).mp huv
      exact ⟨(car _).mpr ⟨x,hx,rfl⟩,(car _).mpr ⟨y,hy,rfl⟩⟩
    · intro u v z huv hvz
      obtain ⟨x,_,rfl⟩ := (k.members _ _).mp (dom huv).1
      obtain ⟨y,_,rfl⟩ := (k.members _ _).mp (dom huv).2
      obtain ⟨d,_,rfl⟩ := (k.members _ _).mp (dom hvz).2
      exact (comp _ _).mp (ho.2.2.1 _ _ _ ((comp _ _).mpr huv) ((comp _ _).mpr hvz))
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := (car _).mp hu
      exact (comp _ _).mp (ho.2.2.2.2 _ ((p.mem h _).mpr hx))
  exact ⟨Y,R,⟨p.sub,car,ord.preorder,rel⟩,ord⟩

omit [N ⊨ ZFC.theory] [D ⊨ ZFC.theory] in
theorem GroundTailPresentation.copyGeneric (p : GroundTailPresentation e S L act Q Z)
    (q : GroundTailPresentation a S L act Q' Z')
    (h : GroundTailCheck e w) (k : GroundTailCheck a w) (back : GroundTailTrace a e)
    (hg : GroundGeneric Q Z (e '' H)) :
    GroundGeneric Q' Z' (a '' H) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (q.mem k x).mpr ((p.mem h x).mp (hg.domain ⟨x,hx,rfl⟩))
  · obtain ⟨_,x,hx,rfl⟩ := hg.nonempty
    exact ⟨_,x,hx,rfl⟩
  · rintro _ v ⟨x,hx,rfl⟩ huv
    obtain ⟨y,_,rfl⟩ := (q.carrier _).mp (q.order.2.1 _ _ huv).2
    obtain ⟨z,hz,hzy⟩ := hg.upward ⟨x,hx,rfl⟩ ((p.comp q _ _).mpr huv)
    exact ⟨z,hz,congrArg a (h.inj hzy)⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,hzx,hzy⟩ := hg.directed ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,(p.comp q _ _).mp hzx,(p.comp q _ _).mp hzy⟩
  · intro A hA
    obtain ⟨B,hB,he⟩ := back S A
    have dense : groundDense Q Z B := by
      constructor
      · intro u hu
        obtain ⟨x,hx,rfl⟩ := (h.members _ _).mp (hB _ hu)
        exact (p.mem h x).mpr ((q.mem k x).mp (hA.1 _ ((he x hx).mpr hu)))
      · intro u hu
        obtain ⟨x,hx,rfl⟩ := (p.carrier _).mp hu
        obtain ⟨v,hv,hvx⟩ := hA.2 _ ((q.mem k _).mpr hx)
        obtain ⟨y,hy,rfl⟩ := (q.carrier _).mp (hA.1 _ hv)
        exact ⟨_,(he y (q.sub y hy)).mp hv,(p.comp q _ _).mpr hvx⟩
    obtain ⟨_,⟨x,hx,rfl⟩,hxB⟩ := hg.meet B dense
    exact ⟨_,⟨x,hx,rfl⟩,(he x ((h.mem x S).mp (hB _ hxB))).mpr hxB⟩

theorem GroundTailPresentation.copy (p : GroundTailPresentation e S L act Q Z)
    (h : GroundTailCheck e w) (k : GroundTailCheck a w)
    (tr : GroundTailTrace e a) (back : GroundTailTrace a e)
    (ho : forcingOrder Q Z (e t)) (hg : GroundGeneric Q Z (e '' H)) :
    ∃ Q' Z', GroundTailPresentation a S L act Q' Z' ∧ forcingOrder Q' Z' (a t) ∧
      GroundGeneric Q' Z' (a '' H) := by
  obtain ⟨Q',Z',q,hq⟩ := p.copyOrder h k tr ho
  exact ⟨Q',Z',q,hq,p.copyGeneric q h k back hg⟩

end Michael.Internal
