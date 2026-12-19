module

public import Michael.Forcing.GroundRelativeLaverMaster

/-! # Ground indices for simultaneous Laver tests

A tuple encodes ((f,g),(E,Y)), with Y the raw value of a name.
The two checked parameters of the test are recovered by first-order
formulas, not by postulating a ground function on all names.
Malformed data are allowed: the relation may then have an empty row.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}

def groundLaverIndex (x f g E Y : M) : Prop :=
  ∃ a b, pairCode x a b ∧ pairCode a f g ∧ pairCode b E Y

def groundLaverIndexF (x f g E Y : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let a := (Fin.last n).castSucc
  let b := Fin.last (n+1)
  exQ (exQ (pairCodeF (l x) a b ⊓ (pairCodeF a (l f) (l g) ⊓ pairCodeF b (l E) (l Y))))

theorem realize_groundLaverIndex (x f g E Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLaverIndexF x f g E Y).Realize a v ↔ groundLaverIndex (v x) (v f) (v g) (v E) (v Y) := by
  simp only [groundLaverIndexF,groundLaverIndex,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,Fin.snoc_castSucc,Fin.snoc_last]

def groundLaverRequest (P R t w x d A : M) : Prop :=
  ∃ f g E Y c b, groundLaverIndex x f g E Y ∧ checkedName P t w c ∧ checkedName P t g b ∧
    groundLaverTestF.Realize default ![P,R,t,w,f,E,Y,c,b,d,A]

/-- Parameters P,R,t,w,x,d,A and bound variables f,g,E,Y,check w,check g. -/
def groundLaverRequestCode : Code 7 :=
  exQ (exQ (exQ (exQ (exQ (exQ (groundLaverIndexF 4 7 8 9 10 ⊓
    (checkedNameF 0 2 3 11 ⊓ (checkedNameF 0 2 8 12 ⊓
      groundReindex groundLaverTestF ![0,1,2,3,7,9,10,11,12,5,6]))))))))

theorem realize_groundLaverRequestCode (a : Empty → M) (v : Fin 7 → M) :
    groundLaverRequestCode.Realize a v ↔ groundLaverRequest (v 0) (v 1) (v 2) (v 3)
        (v 4) (v 5) (v 6) := by
  have e (f g E Y c b : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v f) g) E) Y) c) b ∘
        ![(0 : Fin 13),1,2,3,7,9,10,11,12,5,6] =
        ![v 0,v 1,v 2,v 3,f,E,Y,c,b,v 5,v 6] := by
    funext i; fin_cases i <;> rfl
  have e' : a = default := Subsingleton.elim _ _
  subst a
  simp only [groundLaverRequestCode,groundLaverRequest,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundLaverIndex,realize_checkedName,realize_groundReindex,e]
  rfl

def groundLaverRequestF (P R t w x d A : Fin n) : Code n :=
  groundReindex groundLaverRequestCode ![P,R,t,w,x,d,A]

theorem realize_groundLaverRequest (P R t w x d A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLaverRequestF P R t w x d A).Realize a v ↔
      groundLaverRequest (v P) (v R) (v t) (v w) (v x) (v d) (v A) := by
  rw [groundLaverRequestF,realize_groundReindex,realize_groundLaverRequestCode]
  rfl

variable [M ⊨ ZFC.theory]

theorem groundLaverIndex.exists_code (f g E Y : M) : ∃ x, groundLaverIndex x f g E Y := by
  obtain ⟨a,ha⟩ := pairCode_exists f g
  obtain ⟨b,hb⟩ := pairCode_exists E Y
  obtain ⟨x,hx⟩ := pairCode_exists a b
  exact ⟨x,a,b,hx,ha,hb⟩

theorem groundLaverIndex.inj {f' g' E' Y' : M} (h : groundLaverIndex x f g E Y)
    (h' : groundLaverIndex x f' g' E' Y') : f = f' ∧ g = g' ∧ E = E' ∧ Y = Y' := by
  obtain ⟨a,b,hx,ha,hb⟩ := h
  obtain ⟨a',b',hx',ha',hb'⟩ := h'
  obtain ⟨rfl,rfl⟩ := hx.inj hx'
  exact ⟨(ha.inj ha').1,(ha.inj ha').2,hb.inj hb'⟩

theorem groundLaverIndex.request_iff (hx : groundLaverIndex x f g E Y)
    (ho : forcingOrder P R t) (w d A : M) :
    groundLaverRequest P R t w x d A ↔
      groundLaverTestF.Realize default
        (Fin.snoc (Fin.snoc ![P,R,t,w,f,E,Y,(ho.check w).val,(ho.check g).val] d) A) := by
  have eq : Fin.snoc (Fin.snoc ![P,R,t,w,f,E,Y,(ho.check w).val,(ho.check g).val] d) A =
      ![P,R,t,w,f,E,Y,(ho.check w).val,(ho.check g).val,d,A] := by
    funext j; fin_cases j <;> rfl
  rw [eq]
  constructor
  · rintro ⟨f',g',E',Y',c,b,h',hc,hb,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hx.inj h'
    rw [hc.unique (ho.checked w),hb.unique (ho.checked g)] at h
    exact h
  · exact fun h => ⟨f,g,E,Y,_,_,hx,ho.checked w,ho.checked g,h⟩

end Michael.Internal
