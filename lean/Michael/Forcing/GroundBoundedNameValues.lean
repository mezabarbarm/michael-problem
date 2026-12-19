module

public import Michael.Forcing.GroundFamilyEvaluation
public import Michael.Forcing.GroundOrdinalFunctionCapture

/-! # Bounded values of an arbitrary named relation on a family of names -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBoundedValue (r K x y : M) : Prop :=
  belongs y K ∧ ((∃ z, belongs z K ∧ graphAt r x z) → graphAt r x y)

def groundBoundedValueF (r K x y : Fin n) : Code n :=
  belongsF y K ⊓ impQ
    (exQ (belongsF (Fin.last n) K.castSucc ⊓ graphAtF r.castSucc x.castSucc (Fin.last n)))
    (graphAtF r x y)

theorem realize_groundBoundedValue (r K x y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBoundedValueF r K x y).Realize e v ↔
      groundBoundedValue (v r) (v K) (v x) (v y) := by
  simp only [groundBoundedValueF,groundBoundedValue,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundBoundedNameValue (P R t k r x y : M) : Prop :=
  groundForces P R (groundBoundedValueF (0 : Fin 4) 1 2 3) t ![r,k,x,y]

def groundBoundedNameValueF (P R t k r x y : Fin n) : Code n :=
  groundForcesF (groundBoundedValueF (0 : Fin 4) 1 2 3) P R t ![r,k,x,y]

theorem realize_groundBoundedNameValue (P R t k r x y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBoundedNameValueF P R t k r x y).Realize e v ↔
      groundBoundedNameValue (v P) (v R) (v t) (v k) (v r) (v x) (v y) := by
  rw [groundBoundedNameValueF,realize_groundForces,groundBoundedNameValue]
  have he : v ∘ ![r,k,x,y] = ![v r,v k,v x,v y] := by
    funext i; fin_cases i <;> rfl
  rw [he]

def groundBoundedNameFamily (P R t k r Y N O : M) : Prop :=
  functionOn O Y ∧ ∀ i y, graphAt O i y → groundName P y ∧
    ∃ x, graphAt N i x ∧ groundBoundedNameValue P R t k r x y

def groundBoundedNameFamilyF (P R t k r Y N O : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc
  let x := Fin.last (n+2)
  functionOnF O Y ⊓ allQ (allQ (impQ
    (graphAtF O.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundNameF P.castSucc.castSucc (Fin.last (n+1)) ⊓ exQ
      (graphAtF (l N) i x ⊓ groundBoundedNameValueF (l P) (l R) (l t) (l k) (l r) x y))))

theorem realize_groundBoundedNameFamily (P R t k r Y N O : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBoundedNameFamilyF P R t k r Y N O).Realize e v ↔
      groundBoundedNameFamily (v P) (v R) (v t) (v k) (v r) (v Y) (v N) (v O) := by
  simp only [groundBoundedNameFamilyF,groundBoundedNameFamily,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_functionOn,realize_groundName,realize_graphAt,
    realize_groundBoundedNameValue,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t K k Y N O : M}

theorem groundBoundedNameValue.interpret (ho : forcingOrder P R t)
    {r x y : GroundName P} (h : groundBoundedNameValue P R t (ho.check K).val r.val x.val y.val)
    {G : Set M} (hg : GroundGeneric P R G) :
    groundBoundedValue (hg.interpret ho.preorder r) (hg.embed ho K)
      (hg.interpret ho.preorder x) (hg.interpret ho.preorder y) := by
  let v : Fin 4 → GroundName P := ![r,ho.check K,x,y]
  have he : Subtype.val ∘ v = ![r.val,(ho.check K).val,x.val,y.val] := by
    funext i; fin_cases i <;> rfl
  have h' := (hg.truth ho.preorder (groundBoundedValueF (0 : Fin 4) 1 2 3) v).mpr
    ⟨t,hg.top_mem ho,by rw [he]; exact h⟩
  exact (realize_groundBoundedValue _ _ _ _ _ _).mp h'

variable [Countable M]

set_option maxHeartbeats 1200000 in
theorem forcingOrder.bounded_name_value (ho : forcingOrder P R t)
    (hK : ∃ a, belongs a K) (r x : GroundName P) :
    ∃ y, groundName P y ∧ groundBoundedNameValue P R t (ho.check K).val r.val x.val y := by
  let v : Fin 3 → GroundName P := ![r,ho.check K,x]
  let φ : Code 4 := groundBoundedValueF 0 1 2 3
  obtain ⟨y,hy⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 φ v (by
    intro G hg _
    let _ := hg.zfc ho
    obtain ⟨a,ha⟩ := hK
    by_cases h : ∃ z, belongs z (hg.embed ho K) ∧
        graphAt (hg.interpret ho.preorder r) (hg.interpret ho.preorder x) z
    · obtain ⟨z,hz,hxz⟩ := h
      exact ⟨z,(realize_groundBoundedValue _ _ _ _ _ _).mpr ⟨hz,fun _ => hxz⟩⟩
    · exact ⟨hg.embed ho a,(realize_groundBoundedValue _ _ _ _ _ _).mpr
        ⟨(hg.embed_mem ho a K).mpr ha,fun e => (h e).elim⟩⟩)
  refine ⟨y.val,y.property,?_⟩
  let v' : Fin 4 → GroundName P := Fin.snoc v y
  have he : Subtype.val ∘ v' = ![r.val,(ho.check K).val,x.val,y.val] := by
    funext i; fin_cases i <;> rfl
  unfold groundBoundedNameValue
  rw [← he]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v').mpr
  intro G hg _
  change φ.Realize default (hg.interpret ho.preorder ∘ v')
  rw [show v' = Fin.snoc v y from rfl,Fin.comp_snoc]
  exact hy G hg (hg.top_mem ho)

theorem forcingOrder.bounded_name_family (ho : forcingOrder P R t)
    (hK : ∃ a, belongs a K) (r : GroundName P)
    (hN : functionOn N Y) (hn : ∀ i x, graphAt N i x → groundName P x) :
    ∃ O, groundBoundedNameFamily P R t (ho.check K).val r.val Y N O := by
  obtain ⟨O,hO,he⟩ := ground_uniformize Y (groundNameF 0 8 ⊓ exQ
    (graphAtF 6 7 9 ⊓ groundBoundedNameValueF 0 1 2 3 4 9 8))
    ![P,R,t,(ho.check K).val,r.val,Y,N] (by
      intro i hi
      obtain ⟨x,hix,_⟩ := hN.entry hi
      obtain ⟨y,hy,hv⟩ := ho.bounded_name_value hK r ⟨x,hn i x hix⟩
      simp only [BoundedFormula.realize_inf,exQ,BoundedFormula.realize_ex,
        realize_groundName,realize_graphAt,realize_groundBoundedNameValue]
      exact ⟨y,hy,x,hix,hv⟩)
  simp only [BoundedFormula.realize_inf,exQ,BoundedFormula.realize_ex,
    realize_groundName,realize_graphAt,realize_groundBoundedNameValue] at he
  exact ⟨O,hO,he⟩

theorem groundBoundedNameFamily.range {r : GroundName P} (ho : forcingOrder P R t)
    (h : groundBoundedNameFamily P R t (ho.check K).val r.val Y N O)
    (hn : ∀ i x, graphAt N i x → groundName P x)
    {a : M} (ha : groundFamilyEvaluation P R t Y O a) :
    ho.forcesFunction t ⟨a,ha.2.2.1⟩ Y K := by
  let v : Fin 3 → GroundName P := ![⟨a,ha.2.2.1⟩,ho.check Y,ho.check K]
  have he : Subtype.val ∘ v = ![a,(ho.check Y).val,(ho.check K).val] := by
    funext i; fin_cases i <;> rfl
  change groundForces P R (functionGraphF (0 : Fin 3) 1 2) t _
  rw [← he]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v).mpr
  intro G hg _
  let _ := hg.zfc ho
  apply (realize_functionGraph _ _ _ _ _).mpr
  obtain ⟨D,hD⟩ := ha.function ho hg
  apply hD.restrict_range
  intro u y huy
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho u Y).mp
    ((show functionOn (hg.interpret ho.preorder ⟨a,ha.2.2.1⟩) (hg.embed ho Y) from ⟨D,hD⟩).domain huy)
  obtain ⟨z,hz,_⟩ := h.1.entry hi
  obtain ⟨hzn,x,hx,hv⟩ := h.2 i z hz
  have ez : y = hg.interpret ho.preorder ⟨z,hzn⟩ := hD.single
    ((hg.embed_mem ho i Y).mpr hi) huy (ha.value ho hg hz)
  rw [ez]
  exact (groundBoundedNameValue.interpret ho
    (r := r) (x := ⟨x,hn i x hx⟩) (y := ⟨z,hzn⟩) hv hg).1

end Michael.Internal
