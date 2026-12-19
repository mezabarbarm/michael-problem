module

public import Michael.Forcing.GroundMaster

/-!
# Capturing all decisions by one countable master

Each row supplies the dense set of conditions deciding its value or
incompatible with the starting condition. A master for these tests
bounds all possible values after strengthening, including for an
arbitrary ground set of outputs.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R w K E U q p D A W B x V : M}

def groundDecisionTest (P R p B W x D : M) : Prop :=
  ∀ d, belongs d D ↔ belongs d P ∧
    (¬groundCompatible R d p ∨ ∃ y, groundDecision R p B W x d y)

def groundDecisionTestF (P R p B W x D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let d := Fin.last n
  let y := Fin.last (n+1)
  allQ (iffQ (belongsF d D.castSucc) (belongsF d P.castSucc ⊓
    (notQ (groundCompatibleF R.castSucc d p.castSucc) ⊔
      exQ (groundDecisionF (l R) (l p) (l B) (l W) (l x) d.castSucc y))))

theorem realize_groundDecisionTest (P R p B W x D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDecisionTestF P R p B W x D).Realize a v ↔
      groundDecisionTest (v P) (v R) (v p) (v B) (v W) (v x) (v D) := by
  simp only [groundDecisionTestF,groundDecisionTest,allQ,exQ,iffQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,BoundedFormula.realize_not,
    realize_groundCompatible,realize_belongs,realize_groundDecision,Fin.snoc_castSucc,Fin.snoc_last]

theorem groundDecisionTest.dense (hd : groundDecisionTest P R p B W x D)
    (ho : preorderOn P R) (h : groundDecisionRow R p B W x) : groundDense P R D := by
  refine ⟨fun d hd' => ((hd d).mp hd').1,fun r hr => ?_⟩
  by_cases hc : groundCompatible R r p
  · obtain ⟨s,hsr,hsp⟩ := hc
    obtain ⟨u,y,hus,hy⟩ := h.2 s hsp
    exact ⟨u,(hd u).mpr ⟨(ho.2.1 _ _ hus).1,.inr ⟨y,hy⟩⟩,ho.2.2 _ _ _ hus hsr⟩
  exact ⟨r,(hd r).mpr ⟨hr,.inl hc⟩,ho.1 _ hr⟩

variable [M ⊨ ZFC.theory]

theorem ground_decision_test (P R p B W x : M) : ∃! D, groundDecisionTest P R p B W x D := by
  obtain ⟨D,hD⟩ := ground_separate P (notQ (groundCompatibleF 0 5 1) ⊔
    exQ (groundDecisionF 0 1 2 3 4 5 6)) ![R,p,B,W,x]
  have h : groundDecisionTest P R p B W x D := by
    intro d
    simp only [hD,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_sup,
      BoundedFormula.realize_ex,realize_groundCompatible,realize_groundDecision]
    rfl
  exact ⟨D,h,fun _ h' => extensionality fun d => (h' d).trans (h d).symm⟩

theorem groundMaster.row (hm : groundMaster R U E q) (ho : preorderOn P R)
    (hq : graphAt R q p) (h : groundDecisionRow R p B W x) (hd : belongs D E)
    (ht : groundDecisionTest P R p B W x D) (hv : groundPossibilities R q B W x V) :
    embeds V U := by
  let φ : Code 8 := belongsF 7 5 ⊓ groundDecisionF 0 1 2 3 4 7 6
  have eq (y d : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,p,B,W,x,U] y) d) ↔
      belongs d U ∧ groundDecision R p B W x d y := by
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundDecision]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize V φ ![R,p,B,W,x,U] (by
    intro y hy
    obtain ⟨r,hrq,hyB,hr⟩ := (hv y).mp hy
    obtain ⟨d,hdu,hdd,hc⟩ := hm D hd r hrq
    have hrd := ho.2.2 _ _ _ hrq hq
    have comp : groundCompatible R d p := by
      obtain ⟨s,hsr,hsd⟩ := hc
      exact ⟨s,hsd,ho.2.2 _ _ _ hsr hrd⟩
    obtain ⟨z,hz⟩ := ((ht d).mp hdd).2.resolve_left (fun hn => hn comp)
    have hy' : groundDecision R p B W x r y := ⟨hrd,hyB,hr⟩
    obtain rfl := h.1 _ _ _ _ hy' hz hc
    exact ⟨d,(eq y d).mpr ⟨hdu,hz⟩⟩)
  simp only [eq] at he
  refine ⟨F,hF.bounded_by (fun y d hy => (he y d hy).1),?_⟩
  rintro y z d ⟨hy,hz⟩
  have hdy := (he y d hy).2
  have hdd := ho.1 d (ho.2.1 _ _ hdy.1).1
  exact h.1 _ _ _ _ hdy (he z d hz).2 ⟨d,hdd,hdd⟩

theorem groundMasterSupply.capture (hm : groundMasterSupply P R w)
    (ho : preorderOn P R) (hw : omegaSet w) (hp : belongs p P)
    (ha : embeds A w) (h : groundDecisionTable R p A B W) :
    ∃ q D, graphAt R q p ∧ embeds D w ∧ groundCaptured R q A B W D := by
  obtain ⟨E,F,hF,he⟩ := ground_function A (groundDecisionTestF 0 1 2 3 4 5 6)
    ![P,R,p,B,W] (by
      intro x _
      simp only [realize_groundDecisionTest]
      exact ground_decision_test P R p B W x)
  simp only [realize_groundDecisionTest] at he
  have hd : groundDenseFamily P R E := by
    intro D hD
    obtain ⟨x,hx,hxd⟩ := hF.2 D hD
    exact ((he _ hx _).mp hxd).dense ho (h x hx)
  obtain ⟨q,U,hq,hu,hmaster⟩ := hm p hp E (hF.reverse.trans ha) hd
  obtain ⟨Y,H,hH,he'⟩ := ground_function A (groundPossibilitiesF 0 1 2 3 4 5)
    ![R,q,B,W] (by
      intro x _
      simp only [realize_groundPossibilities]
      exact ground_possibilities R q B W x)
  simp only [realize_groundPossibilities] at he'
  obtain ⟨D,hD⟩ := ground_union Y
  refine ⟨q,D,hq,hw.indexSize.union ha (show functionOn H A from ⟨Y,hH.1⟩) ?_ ?_,?_⟩
  · intro x hx V hv
    obtain ⟨T,ht,hxt,_⟩ := hF.1.2 x hx
    exact (hmaster.row ho hq (h x hx) ht ((he x hx _).mp hxt) ((he' x hx _).mp hv)).trans hu
  · intro y hy
    obtain ⟨V,hv,hyv⟩ := (hD y).mp hy
    obtain ⟨x,hx,hxv⟩ := hH.2 V hv
    exact ⟨x,hx,V,hxv,hyv⟩
  · intro x hx r y hr
    obtain ⟨V,hv,hxv,_⟩ := hH.1.2 x hx
    exact (hD y).mpr ⟨V,hv,(((he' x hx _).mp hxv) y).mpr ⟨r,hr⟩⟩

theorem groundMasterSupply.countable_capture (hm : groundMasterSupply P R w)
    (ho : preorderOn P R) (hw : omegaSet w) (hk : groundHartogs w K) :
    groundCountableCapture P R w K :=
  fun _ hp A ha _ h => hm.capture ho hw hp (hk.small A ha) h

end Michael.Internal
