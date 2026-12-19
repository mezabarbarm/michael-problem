module

public import Michael.Forcing.GroundClosedWitnesses

/-!
# Master conditions relative to an old set of labels

Inside a generic extension, f relates a ground label to the value it
represents in the new coordinate. The operation witnessing properness
can be reflected to the old label set X. It is then enough to close a
subset U of X, with no parameters from the extension in U.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Q Z X f w U W F q : M}

def groundFiberMaster (Q Z X f U q : M) : Prop :=
  ∀ D, belongs D U → isSubset D X → ∀ Y, groundGraphImage f D Y →
    groundDense Q Z Y → ∀ r, graphAt Z r q →
      ∃ d, belongs d U ∧ belongs d D ∧ ∃ y, graphAt f d y ∧ groundCompatible Z r y

def groundFiberMasterF (Q Z X f U q : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let D := (Fin.last n).castSucc
  let Y := Fin.last (n+1)
  let r := Fin.last (n+2)
  let d := Fin.last (n+3)
  let y := Fin.last (n+4)
  allQ (impQ (belongsF (Fin.last n) U.castSucc) (impQ (isSubsetF (Fin.last n) X.castSucc)
    (allQ (impQ (groundGraphImageF (l f) D Y) (impQ (groundDenseF (l Q) (l Z) Y)
      (allQ (impQ (graphAtF (l Z).castSucc r (l q).castSucc)
        (exQ (belongsF d (l U).castSucc.castSucc ⊓ (belongsF d D.castSucc.castSucc ⊓
          exQ (graphAtF (l f).castSucc.castSucc.castSucc d.castSucc y ⊓
            groundCompatibleF (l Z).castSucc.castSucc.castSucc r.castSucc.castSucc y)))))))))))

theorem realize_groundFiberMaster (Q Z X f U q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFiberMasterF Q Z X f U q).Realize a v ↔
      groundFiberMaster (v Q) (v Z) (v X) (v f) (v U) (v q) := by
  simp only [groundFiberMasterF,groundFiberMaster,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_isSubset,realize_groundGraphImage,realize_groundDense,
    realize_graphAt,realize_groundCompatible,Fin.snoc_last,Fin.snoc_castSucc]

def groundFiberTarget (Q Z X f U W q : M) : Prop :=
  (∃ x, belongs x W ∧ ∃ y, graphAt f x y ∧ graphAt Z q y) ∧ groundFiberMaster Q Z X f U q

def groundFiberTargetF (Q Z X f U W q : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let y := Fin.last (n+1)
  exQ (belongsF (Fin.last n) W.castSucc ⊓
    exQ (graphAtF (l f) x y ⊓ graphAtF (l Z) (l q) y)) ⊓ groundFiberMasterF Q Z X f U q

theorem realize_groundFiberTarget (Q Z X f U W q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFiberTargetF Q Z X f U W q).Realize a v ↔
      groundFiberTarget (v Q) (v Z) (v X) (v f) (v U) (v W) (v q) := by
  simp only [groundFiberTargetF,groundFiberTarget,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundFiberMaster,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundFiberClosed (Q Z X f U : M) : Prop :=
  ∀ W, belongs W U → isSubset W X → (∃ x, belongs x W ∧ ∃ y, graphAt f x y) →
    ∃ q, groundFiberTarget Q Z X f U W q

def groundFiberClosedF (Q Z X f U : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let W := Fin.last n
  let x := Fin.last (n+1)
  let y := Fin.last (n+2)
  allQ (impQ (belongsF W U.castSucc) (impQ (isSubsetF W X.castSucc)
    (impQ (exQ (belongsF x W.castSucc ⊓ exQ (graphAtF (l f).castSucc x.castSucc y)))
      (exQ (groundFiberTargetF (l Q) (l Z) (l X) (l f) (l U) W.castSucc x)))))

theorem realize_groundFiberClosed (Q Z X f U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFiberClosedF Q Z X f U).Realize a v ↔
      groundFiberClosed (v Q) (v Z) (v X) (v f) (v U) := by
  simp only [groundFiberClosedF,groundFiberClosed,exQ,allQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_isSubset,realize_graphAt,realize_groundFiberTarget,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundFiberOps (Q Z X f w F : M) : Prop :=
  groundOpSmall w X F ∧ ∀ U, isSubset U X → embeds U w → groundOpClosed w F U →
    groundFiberClosed Q Z X f U

def groundFiberOpsF (Q Z X f w F : Fin n) : Code n :=
  let U := Fin.last n
  groundOpSmallF w X F ⊓ allQ (impQ (isSubsetF U X.castSucc) (impQ (embedsF U w.castSucc)
    (impQ (groundOpClosedF w.castSucc F.castSucc U)
      (groundFiberClosedF Q.castSucc Z.castSucc X.castSucc f.castSucc U))))

theorem realize_groundFiberOps (Q Z X f w F : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFiberOpsF Q Z X f w F).Realize a v ↔
      groundFiberOps (v Q) (v Z) (v X) (v f) (v w) (v F) := by
  simp only [groundFiberOpsF,groundFiberOps,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundOpSmall,
    realize_isSubset,realize_embeds,realize_groundOpClosed,realize_groundFiberClosed,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_fiber_image (hf : ∀ x y, graphAt f x y → belongs y Q) (W : M) :
    ∃ Y, groundGraphImage f W Y ∧ isSubset Y Q := by
  obtain ⟨Y,hy⟩ := ground_separate Q (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![W,f]
  have h (y : M) : belongs y Y ↔ belongs y Q ∧ ∃ x, belongs x W ∧ graphAt f x y := by
    simp only [hy,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,realize_belongs,
      realize_graphAt]
    rfl
  refine ⟨Y,fun y => (h y).trans ⟨And.right,?_⟩,fun _ e => ((h _).mp e).1⟩
  rintro ⟨x,hx,e⟩
  exact ⟨hf _ _ e,x,hx,e⟩

theorem groundProper.fiber_ops (hp : groundProper Q Z w) (hw : omegaSet w)
    (X : M) (hf : ∀ x y, graphAt f x y → belongs y Q) :
    ∃ F, groundFiberOps Q Z X f w F := by
  obtain ⟨A,F,ha,hf',hp⟩ := hp
  obtain ⟨B,hb⟩ := ground_powerset Q
  obtain ⟨C,hc⟩ := ground_union₂ A B
  obtain ⟨T,ht⟩ := ground_union₂ C X
  have haT : isSubset A T := fun _ h => (ht _).mpr (.inl ((hc _).mpr (.inl h)))
  have hbT : isSubset B T := fun _ h => (ht _).mpr (.inl ((hc _).mpr (.inr h)))
  have hxT : isSubset X T := fun _ h => (ht _).mpr (.inr h)
  have h := (hp.enlarge hw ha hf' haT).and hw ((groundClosedSets.images hw T f).and hw
    ((groundClosedSets.select_member hw T).and hw (groundClosedSets.select_graph hw T f)))
  have h' : groundClosedSets w X (groundFiberClosed Q Z X f) := by
    apply (h.project hw hxT).imp
    rintro U _ _ ⟨V,_,_,⟨hm,himg,hsel,hgraph⟩,hu⟩ W hwU hWX ⟨x,hx,y,hxy⟩
    obtain ⟨Y,hY,hyQ⟩ := ground_fiber_image hf W
    have hyV := himg W ((hu W).mp hwU).1 Y (hbT Y ((hb _).mpr hyQ)) hY
    obtain ⟨z,hzV,hzY⟩ := hsel Y hyV ⟨y,haT _ (ha.1 _ (hf x y hxy)),
      (hY y).mpr ⟨x,hx,hxy⟩⟩
    obtain ⟨q,hq,hmq⟩ := hm z (hyQ _ hzY) hzV
    obtain ⟨a,haW,haz⟩ := (hY z).mp hzY
    refine ⟨q,⟨a,haW,z,haz,hq⟩,?_⟩
    intro D hdU hDX E he hd r hr
    have hdV := ((hu D).mp hdU).1
    have heV := himg D hdV E (haT _ (ha.2 E hd)) he
    obtain ⟨e,heV',heE,hcompat⟩ := hmq E heV hd r hr
    obtain ⟨d,hdD,hde⟩ := (he e).mp heE
    obtain ⟨b,hbV,hbD,hbe⟩ := hgraph D hdV e heV' ⟨d,hxT _ (hDX _ hdD),hdD,hde⟩
    exact ⟨b,(hu b).mpr ⟨hbV,hDX _ hbD⟩,hbD,e,hbe,hcompat⟩
  exact h'

end Michael.Internal
