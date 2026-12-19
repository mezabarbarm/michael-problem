module

public import Michael.Forcing.GroundRelativeLaverPredensityPick

/-!
# First order form of the two-name witness

This coding makes the auxiliary choices available to internal
uniformization. It first checks all old parameters; the generic filter,
the current word, and the two outputs are names, not checked values.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

set_option maxHeartbeats 2000000

def groundWordSequenceForce (P R c w L b B W σ Z τ J D I d x v m a A N Y : M) : Prop :=
  ∃ cw cL cb cB cW cσ cZ cτ cJ cD cd cx cm ca cA,
    checkedName P c w cw ∧
    checkedName P c L cL ∧
    checkedName P c b cb ∧
    checkedName P c B cB ∧
    checkedName P c W cW ∧
    checkedName P c σ cσ ∧
    checkedName P c Z cZ ∧
    checkedName P c τ cτ ∧
    checkedName P c J cJ ∧
    checkedName P c D cD ∧
    checkedName P c d cd ∧
    checkedName P c x cx ∧
    checkedName P c m cm ∧
    checkedName P c a ca ∧
    checkedName P c A cA ∧
    groundForces P R groundWordSequenceF c ![cw,cL,cb,cB,cW,cσ,cZ,cτ,cJ,cD,I,cd,cx,v,cm,ca,cA,N,Y]

def groundWordSequenceForceF {n : ℕ} (P R c w L b B W σ Z τ J D I d x v m a A N Y : Fin n) : Code n :=
  groundReindex (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ 
    (checkedNameF 0 2 3 22 ⊓ 
    (checkedNameF 0 2 4 23 ⊓ 
    (checkedNameF 0 2 5 24 ⊓ 
    (checkedNameF 0 2 6 25 ⊓ 
    (checkedNameF 0 2 7 26 ⊓ 
    (checkedNameF 0 2 8 27 ⊓ 
    (checkedNameF 0 2 9 28 ⊓ 
    (checkedNameF 0 2 10 29 ⊓ 
    (checkedNameF 0 2 11 30 ⊓ 
    (checkedNameF 0 2 12 31 ⊓ 
    (checkedNameF 0 2 14 32 ⊓ 
    (checkedNameF 0 2 15 33 ⊓ 
    (checkedNameF 0 2 17 34 ⊓ 
    (checkedNameF 0 2 18 35 ⊓ 
    (checkedNameF 0 2 19 36 ⊓ groundForcesF groundWordSequenceF 0 1 2 ![22,23,24,25,26,27,28,29,30,31,13,32,33,16,34,35,36,20,21]))))))))))))))))))))))))))))))
    ![P,R,c,w,L,b,B,W,σ,Z,τ,J,D,I,d,x,v,m,a,A,N,Y]

theorem realize_groundWordSequenceForce {n : ℕ} (P R c w L b B W σ Z τ J D I d x v m a A N Y : Fin n)
    (u : Empty → M) (r : Fin n → M) :
    (groundWordSequenceForceF P R c w L b B W σ Z τ J D I d x v m a A N Y).Realize u r ↔
      groundWordSequenceForce (r P) (r R) (r c) (r w) (r L) (r b) (r B) (r W) (r σ) (r Z) (r τ) (r J) (r D) (r I) (r d) (r x) (r v) (r m) (r a) (r A) (r N) (r Y) := by
  simp only [groundWordSequenceForceF,realize_groundReindex,groundWordSequenceForce,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_checkedName,realize_groundForces]
  have eq (cw cL cb cB cW cσ cZ cτ cJ cD cd cx cm ca cA : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (r ∘ ![P,R,c,w,L,b,B,W,σ,Z,τ,J,D,I,d,x,v,m,a,A,N,Y]) cw) cL) cb) cB) cW) cσ) cZ) cτ) cJ) cD) cd) cx) cm) ca) cA) ∘
        ![(22 : Fin 37),23,24,25,26,27,28,29,30,31,13,32,33,16,34,35,36,20,21] =
        ![cw,cL,cb,cB,cW,cσ,cZ,cτ,cJ,cD,r I,cd,cx,r v,cm,ca,cA,r N,r Y] := by
    funext i; fin_cases i <;> rfl
  simp only [eq]
  rfl

variable {τ σ c d x J D a : M}
variable {ho : forcingOrder P R c}

theorem groundWordSequenceNames.force_iff [Countable M] {I v N Y : GroundName P} :
    groundWordSequenceForce P R c w L b B W σ Z τ J D I.val d x v.val m a A N.val Y.val ↔
      groundWordSequenceNames ho w L b B W σ Z τ J D d x m a A I v N Y := by
  let r : Fin 19 → GroundName P := ![ho.check w,ho.check L,ho.check b,ho.check B,ho.check W,ho.check σ,ho.check Z,ho.check τ,ho.check J,ho.check D,I,ho.check d,ho.check x,v,ho.check m,ho.check a,ho.check A,N,Y]
  have eq : Subtype.val ∘ r = ![(ho.check w).val,(ho.check L).val,(ho.check b).val,(ho.check B).val,(ho.check W).val,(ho.check σ).val,(ho.check Z).val,(ho.check τ).val,(ho.check J).val,(ho.check D).val,I.val,(ho.check d).val,(ho.check x).val,v.val,(ho.check m).val,(ho.check a).val,(ho.check A).val,N.val,Y.val] := by
    funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨cw,cL,cb,cB,cW,cσ,cZ,cτ,cJ,cD,cd,cx,cm,ca,cA,hcw,hcL,hcb,hcB,hcW,hcσ,hcZ,hcτ,hcJ,hcD,hcd,hcx,hcm,hca,hcA,h⟩ G hg
    let _ := hg.zfc ho
    obtain rfl := hcw.unique (ho.checked w)
    obtain rfl := hcL.unique (ho.checked L)
    obtain rfl := hcb.unique (ho.checked b)
    obtain rfl := hcB.unique (ho.checked B)
    obtain rfl := hcW.unique (ho.checked W)
    obtain rfl := hcσ.unique (ho.checked σ)
    obtain rfl := hcZ.unique (ho.checked Z)
    obtain rfl := hcτ.unique (ho.checked τ)
    obtain rfl := hcJ.unique (ho.checked J)
    obtain rfl := hcD.unique (ho.checked D)
    obtain rfl := hcd.unique (ho.checked d)
    obtain rfl := hcx.unique (ho.checked x)
    obtain rfl := hcm.unique (ho.checked m)
    obtain rfl := hca.unique (ho.checked a)
    obtain rfl := hcA.unique (ho.checked A)
    rw [← eq] at h
    exact (realize_groundWordSequence _ _).mp
      ((groundForces_iff_generics ho.preorder ho.2.2.2.1 _ r).mp h _ hg (hg.top_mem ho))
  · intro h
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ho.checked w,ho.checked L,ho.checked b,ho.checked B,ho.checked W,ho.checked σ,ho.checked Z,ho.checked τ,ho.checked J,ho.checked D,ho.checked d,ho.checked x,ho.checked m,ho.checked a,ho.checked A,?_⟩
    rw [← eq]
    apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ r).mpr
    intro G hg _
    let _ := hg.zfc ho
    exact (realize_groundWordSequence _ _).mpr (h _ hg)

end Michael.Internal
