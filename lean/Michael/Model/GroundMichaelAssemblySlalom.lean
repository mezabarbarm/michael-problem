module

public import Michael.Forcing.GroundTailFactorReverseTrace
public import Michael.Forcing.GroundTailFactorData
public import Michael.First.GroundFactorInsertion

/-! # Moving a slalom between two presentations of a forcing extension

A slalom in one presentation need not have old entries. We first
intersect each row with the specified old alphabet. The intersection
is internally finite, hence old, and the whole function into the old
power set transfers by the trace on a single old product. Finiteness
and the bound on the row sizes are internal throughout.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M N D : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  [language.Structure N] [N ⊨ ZFC.theory] [language.Structure D] [D ⊨ ZFC.theory]
variable {e : M → N} {a : M → D} {w A B : M} {f Y : N} {g : D}

theorem GroundTailCheck.graph_iff (h : GroundTailCheck e w) (u i j : M) :
    graphAt (e u) (e i) (e j) ↔ graphAt u i j := by
  obtain ⟨t,ht⟩ := pairCode_exists i j
  rw [graphAt_iff ((h.pair _ _ _).mpr ht),graphAt_iff ht,h.mem]

theorem GroundTailCheck.push_function (h : GroundTailCheck e w) {u : M}
    (hu : functionGraph u A B) : functionGraph (e u) (e A) (e B) := by
  constructor
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (h.members _ _).mp hz
    obtain ⟨i,hi,j,hj,ht'⟩ := hu.1 _ ht
    exact ⟨_,(h.mem _ _).mpr hi,_,(h.mem _ _).mpr hj,(h.pair _ _ _).mpr ht'⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (h.members _ _).mp hx
    obtain ⟨j,hj,hij,huniq⟩ := hu.2 _ hi
    refine ⟨_,(h.mem _ _).mpr hj,(h.graph_iff _ _ _).mpr hij,?_⟩
    rintro y ⟨z,hz,hp⟩
    obtain ⟨t,ht,rfl⟩ := (h.members _ _).mp hz
    obtain ⟨i',_,j',_,ht'⟩ := hu.1 _ ht
    obtain ⟨he,rfl⟩ := hp.inj ((h.pair _ _ _).mpr ht')
    obtain rfl := h.inj he
    exact congrArg e (huniq _ ⟨t,ht,ht'⟩)

theorem GroundTailCheck.pull_function (h : GroundTailCheck e w) {u : M}
    (hu : functionGraph (e u) (e A) (e B)) : functionGraph u A B := by
  constructor
  · intro z hz
    obtain ⟨i,hi,j,hj,hp⟩ := hu.1 _ ((h.mem _ _).mpr hz)
    obtain ⟨x,hx,rfl⟩ := (h.members _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := (h.members _ _).mp hj
    exact ⟨x,hx,y,hy,(h.pair _ _ _).mp hp⟩
  · intro i hi
    obtain ⟨j,hj,hij,huniq⟩ := hu.2 _ ((h.mem _ _).mpr hi)
    obtain ⟨y,hy,rfl⟩ := (h.members _ _).mp hj
    exact ⟨y,hy,(h.graph_iff _ _ _).mp hij,
      fun t ht => h.inj (huniq _ ((h.graph_iff _ _ _).mpr ht))⟩

theorem GroundTailTrace.function_graph (tr : GroundTailTrace e a)
    (h : GroundTailCheck e w) (k : GroundTailCheck a w)
    (hf : functionGraph f (e A) (e B)) :
    ∃ g, functionGraph g (a A) (a B) ∧ ∀ i, belongs i A → ∀ j, belongs j B →
      (graphAt f (e i) (e j) ↔ graphAt g (a i) (a j)) := by
  obtain ⟨g,hs,he⟩ := tr.graph h k A B f
  refine ⟨g,⟨hs,?_⟩,he⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := (k.members _ _).mp hu
  obtain ⟨d,hd,hid,hdu⟩ := hf.2 _ ((h.mem _ _).mpr hi)
  obtain ⟨d,hd0,rfl⟩ := (h.members _ _).mp hd
  refine ⟨_,(k.mem _ _).mpr hd0,(he i hi d hd0).mp hid,?_⟩
  intro v hv
  have hvB : belongs v (a B) := by
    obtain ⟨z,hz,hp⟩ := hv
    obtain ⟨x,_,y,hy,hp'⟩ := hs z hz
    obtain ⟨_,rfl⟩ := hp.inj hp'
    exact hy
  obtain ⟨j,hj,rfl⟩ := (k.members _ _).mp hvB
  exact congrArg a (h.inj (hdu _ ((he i hi j hj).mpr hv)))

theorem GroundTailTrace.slalom (tr : GroundTailTrace e a)
    (h : GroundTailCheck e w) (k : GroundTailCheck a w)
    (hf : groundWidth (e w) f) (hg : groundWidth (a w) g)
    (he : ∀ i, belongs i w → ∀ j, belongs j w →
      (graphAt f (e i) (e j) ↔ graphAt g (a i) (a j)))
    (hY : groundSlalom (e w) f Y) (A : M) :
    ∃ Z, groundSlalom (a w) g Z ∧ ∀ i, belongs i w → ∀ u, belongs u A →
      ∀ X, graphAt Y (e i) X → belongs (e u) X →
        ∃ W, graphAt Z (a i) W ∧ belongs (a u) W := by
  obtain ⟨P,hP⟩ := ground_powerset A
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓
    allQ (iffQ (belongsF 5 3) (belongsF 5 4 ⊓ belongsF 5 1)))
  have eq (i z : N) : φ.Realize default (Fin.snoc (Fin.snoc ![Y,e A] i) z) ↔
      ∃ X, graphAt Y i X ∧ ∀ t, belongs t z ↔ belongs t X ∧ belongs t (e A) := by
    simp only [φ,exQ,allQ,iffQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_all,BoundedFormula.realize_iff,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨F,hF,hsel⟩ := ground_uniformize (e w) φ ![Y,e A] (by
    intro i hi
    obtain ⟨X,hX,_⟩ := hY.1.entry hi
    obtain ⟨z,hz⟩ := ground_separate X (belongsF 1 0) ![e A]
    simp only [realize_belongs] at hz
    exact ⟨z,(eq _ _).mpr ⟨X,hX,hz⟩⟩)
  simp only [eq] at hsel
  have small (i z : N) (hz : graphAt F i z) :
      belongs z (e P) ∧ groundFinite z (e w) ∧ ∀ j, graphAt f i j → embeds z j := by
    obtain ⟨X,hX,hr⟩ := hsel i z hz
    have emb (j : N) (hj : graphAt f i j) : embeds z j :=
      (hY.2 _ _ hX _ hj).of_subset (fun t ht => ((hr t).mp ht).1)
    obtain ⟨j,hj,hij,_⟩ := hf.1.2 _ (hF.domain hz)
    have fin : groundFinite z (e w) := ⟨j,hj,emb j hij⟩
    obtain ⟨s,rfl,_,hs⟩ := h.oldFin fin (A := A) (fun t ht => ((hr t).mp ht).2)
    exact ⟨(h.mem _ _).mpr ((hP _).mpr hs),fin,emb⟩
  obtain ⟨Z,hZ,hZ'⟩ := tr.function_graph h k (A := w) (B := P)
    (hF.bounded_by (fun i z hz => (small i z hz).1))
  refine ⟨Z,⟨⟨_,hZ⟩,?_⟩,?_⟩
  · intro i W hiW j hij
    have hi := (show functionOn Z (a w) from ⟨_,hZ⟩).domain hiW
    obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
    obtain ⟨j,hj,rfl⟩ := (k.members _ _).mp (hg.1.value ((k.mem _ _).mpr hi0) hij)
    obtain ⟨W,hW,rfl⟩ := (k.members _ _).mp (hZ.value ((k.mem _ _).mpr hi0) hiW)
    have hFW := (hZ' i hi0 W hW).mpr hiW
    obtain ⟨_,hfin,hbound⟩ := small _ _ hFW
    obtain ⟨r,hr,hrfin,_⟩ := h.oldFin hfin ((h.subset _ _).mpr ((hP W).mp hW))
    obtain rfl := h.inj hr
    exact k.pushEmb (h.pullEmb hrfin (groundFinite.omega_member hj) (hbound _ ((he i hi0 j hj).mpr hij)))
  · intro i hi u hu X hX huX
    obtain ⟨z,hz,_⟩ := hF.entry ((h.mem _ _).mpr hi)
    obtain ⟨Y',hY',hz'⟩ := hsel _ _ hz
    obtain rfl := hY.1.single hY' hX
    obtain ⟨z,hzP,rfl⟩ := (h.members _ _).mp (small _ _ hz).1
    exact ⟨a z,(hZ' i hi z hzP).mp hz,(k.mem _ _).mpr
      ((h.mem _ _).mp ((hz' _).mpr ⟨huX,(h.mem _ _).mpr hu⟩))⟩

end Michael.Internal
