module

public import Michael.Forcing.GroundClosedWitnesses
public import Michael.Forcing.GroundMaximum

/-!
# Enumerating every row of an operation by one function

A function from finite tuples times the internal omega to a nonempty
carrier covers the rows. This is the form used for decision tables.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R p w X T D F f x : M}

def groundEnumRow (w X F t g : M) : Prop :=
  functionGraph g w X ∧ ∀ x, graphAt F t x → ∃ i, graphAt g i x

def groundEnumRowF (w X F t g : Fin n) : Code n :=
  functionGraphF g w X ⊓ allQ (impQ (graphAtF F.castSucc t.castSucc (Fin.last n))
    (exQ (graphAtF g.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundEnumRow (w X F t g : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundEnumRowF w X F t g).Realize a v ↔
      groundEnumRow (v w) (v X) (v F) (v t) (v g) := by
  simp only [groundEnumRowF,groundEnumRow,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_functionGraph,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundOpEnumeration (D X F f : M) : Prop :=
  functionGraph f D X ∧ ∀ t x, graphAt F t x →
    (∃ a, belongs a D ∧ ∃ i, pairCode a t i) →
      ∃ b, graphAt f b x ∧ ∃ j, pairCode b t j

def groundOpEnumerationF (D X F f : Fin n) : Code n :=
  let t := (Fin.last n).castSucc
  let x := Fin.last (n+1)
  let a := Fin.last (n+2)
  let i := Fin.last (n+3)
  let l := fun k : Fin n => k.castSucc.castSucc
  functionGraphF f D X ⊓ allQ (allQ (impQ (graphAtF (l F) t x)
    (impQ (exQ (belongsF a (l D).castSucc ⊓ exQ (pairCodeF a.castSucc t.castSucc.castSucc i)))
      (exQ (graphAtF (l f).castSucc a x.castSucc ⊓
        exQ (pairCodeF a.castSucc t.castSucc.castSucc i))))))

theorem realize_groundOpEnumeration (D X F f : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundOpEnumerationF D X F f).Realize a v ↔
      groundOpEnumeration (v D) (v X) (v F) (v f) := by
  simp only [groundOpEnumerationF,groundOpEnumeration,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_functionGraph,realize_graphAt,realize_belongs,
    realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundOpSmall.enumerate (hf : groundOpSmall w X F)
    (hx : belongs x X) (ht : groundSequences T X w) (hd : groundProduct D T w) :
    ∃ f, groundOpEnumeration D X F f := by
  obtain ⟨G,hG,hg⟩ := ground_uniformize T (groundEnumRowF 0 1 2 3 4) ![w,X,F] (by
    intro t hT
    simp only [realize_groundEnumRow]
    change ∃ g, groundEnumRow w X F t g
    obtain ⟨B,hb,hrow⟩ := hf t ((ht t).mp hT)
    obtain ⟨Y,hY⟩ := ground_separate X (graphAtF 0 1 2) ![F,t]
    have hy (a : M) : belongs a Y ↔ graphAt F t a := by
      simp only [hY,realize_graphAt]
      exact ⟨And.right,fun h => ⟨(hrow _ h).1,h⟩⟩
    by_cases h : ∃ a, belongs a Y
    · obtain ⟨a,ha⟩ := h
      have hs : isSubset Y B := fun _ e => (hrow _ ((hy _).mp e)).2
      obtain ⟨g,hg,ho⟩ := (hb.of_subset hs).surjection ha
      refine ⟨g,hg.widen (fun _ e => (hrow _ ((hy _).mp e)).1),fun y e => ?_⟩
      obtain ⟨i,_,hi⟩ := ho y ((hy _).mpr e)
      exact ⟨i,hi⟩
    · obtain ⟨g,hg,_⟩ := ground_definable_function w X (sameF 2 0) ![x] (fun _ y => y = x)
        (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨x,rfl,fun _ e => e⟩)
        (fun _ _ _ e => e.symm ▸ hx)
      exact ⟨g,hg,fun y e => (h ⟨y,(hy _).mpr e⟩).elim⟩)
  simp only [realize_groundEnumRow] at hg
  have row (t g : M) (e : graphAt G t g) : groundEnumRow w X F t g := hg t g e
  let r := fun a y => ∃ t i g, pairCode a t i ∧ graphAt G t g ∧ graphAt g i y
  obtain ⟨f,hf',he⟩ := ground_definable_function D X
    (exQ (exQ (exQ (pairCodeF 1 3 4 ⊓ (graphAtF 0 3 5 ⊓ graphAtF 5 4 2))))) ![G] r (by
      intro a y
      simp only [r,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_graphAt]
      rfl) (by
      intro a ha
      obtain ⟨t,ht,i,hi,ep⟩ := (hd a).mp ha
      obtain ⟨g,eg,_⟩ := hG.entry ht
      obtain ⟨y,_,ey,hu⟩ := (row _ _ eg).1.2 i hi
      refine ⟨y,⟨t,i,g,ep,eg,ey⟩,?_⟩
      rintro u ⟨t',i',g',ep',eg',eu⟩
      obtain ⟨rfl,rfl⟩ := ep.inj ep'
      obtain rfl := hG.single eg eg'
      exact hu _ eu) (by
      rintro _ _ y ⟨_,_,g,_,eg,ey⟩
      have h := (row _ _ eg).1
      exact h.value ((show functionOn g w from ⟨X,h⟩).domain ey) ey)
  refine ⟨f,hf',?_⟩
  rintro t y e ⟨a,ha,i,hp⟩
  obtain ⟨t',ht',i',_,hp'⟩ := (hd a).mp ha
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  obtain ⟨g,eg,_⟩ := hG.entry ht'
  obtain ⟨j,hj⟩ := (row _ _ eg).2 _ e
  have hjw := (show functionOn g w from ⟨X,(row _ _ eg).1⟩).domain hj
  obtain ⟨b,hb⟩ := pairCode_exists t j
  have hbD := (hd b).mpr ⟨t,ht',j,hjw,hb⟩
  exact ⟨b,(he b hbD y).mpr ⟨t,j,g,hb,eg,hj⟩,j,hb⟩

theorem groundOpEnumeration.closed {U : M} (h : groundOpEnumeration D X F f)
    (hw : omegaSet w) (ht : groundSequences T X w) (hd : groundProduct D T w)
    (hu : isSubset U X)
    (hc : ∀ t, groundFiniteSequence t U w → ∀ i, belongs i w →
      ∀ a y, pairCode a t i → graphAt f a y → belongs y U) :
    groundOpClosed w F U := by
  intro t htu y e
  obtain ⟨i,hi,_⟩ := hw.1.1
  obtain ⟨a,ha⟩ := pairCode_exists t i
  obtain ⟨b,hb,j,hj⟩ := h.2 _ _ e ⟨a,(hd _).mpr ⟨t,(ht _).mpr (htu.widen hu),i,hi,ha⟩,i,ha⟩
  obtain ⟨t',_,j',hj',hpair⟩ := (hd b).mp ((show functionOn f D from ⟨X,h.1⟩).domain hb)
  obtain ⟨rfl,rfl⟩ := hj.inj hpair
  exact hc t htu _ hj' b y hj hb

theorem groundMaximum_generics [Countable M] (ho : preorderOn P R) (hp : belongs p P)
    (φ : Code (n+1)) (v : Fin n → GroundName P)
    (h : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ x, φ.Realize default (Fin.snoc (hg.interpret ho ∘ v) x)) :
    ∃ a : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      φ.Realize default (Fin.snoc (hg.interpret ho ∘ v) (hg.interpret ho a)) := by
  have hf := (groundForces_iff_generics ho hp φ.ex v).mpr (fun G hg hpg =>
    BoundedFormula.realize_ex.mpr (h G hg hpg))
  obtain ⟨a,ha,hf⟩ := hf.maximum ho (fun i => (v i).property)
  let v' : Fin (n+1) → GroundName P := Fin.snoc v ⟨a,ha⟩
  have eq : Subtype.val ∘ v' = Fin.snoc (Subtype.val ∘ v) a := by
    rw [show v' = Fin.snoc v ⟨a,ha⟩ from rfl,Fin.comp_snoc]
  rw [← eq] at hf
  refine ⟨⟨a,ha⟩,fun G hg hpg => ?_⟩
  have e := (groundForces_iff_generics ho hp φ v').mp hf G hg hpg
  rw [show v' = Fin.snoc v ⟨a,ha⟩ from rfl,Fin.comp_snoc] at e
  exact e

end Michael.Internal
