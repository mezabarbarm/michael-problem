module

public import Michael.Forcing.GroundCSLaverClosure

/-! # A first-order code for simultaneous reading at a prefix

The object quantified over in the extension is the checked set of
old g-slaloms in U, not the class of locally valid new slaloms in U[G].
Thus no downward absoluteness of the width predicate is needed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w f g h d m U A S B E D p q P R t H X T K I V : M}

def groundCSGenericRead (w d E V F : M) : Prop :=
  groundCSLists w d F → ∃ L, belongs L V ∧ ∀ i b, belongs i w → graphAt d i b →
    ∀ k, belongs k b → ∀ W, graphAt F k W →
      ∀ X Z Q, graphAt E i X → graphAt W i Z → graphAt L i Q →
        ∀ y, belongs y X → belongs y Z → belongs y Q

def groundCSGenericReadF : Code 5 :=
  let row : Code 13 := impQ (graphAtF 2 6 10) (impQ (graphAtF 9 6 11)
    (impQ (graphAtF 5 6 12) (allQ (impQ (belongsF 13 10)
      (impQ (belongsF 13 11) (belongsF 13 12))))))
  let sel : Code 8 := allQ (impQ (belongsF 8 7) (allQ
    (impQ (graphAtF 4 8 9) (allQ (allQ (allQ row))))))
  impQ (functionOnF 4 0 ⊓ allQ (allQ (impQ (graphAtF 4 5 6) (groundSlalomF 0 1 6))))
    (exQ (belongsF 5 3 ⊓ allQ (allQ (impQ (belongsF 6 0) (impQ (graphAtF 1 6 7) sel)))))

theorem realize_groundCSGenericRead (a : Empty → M) (v : Fin 5 → M) :
    groundCSGenericReadF.Realize a v ↔
      groundCSGenericRead (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp only [groundCSGenericReadF,groundCSGenericRead,groundCSLists,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundSlalom,realize_functionOn,
    realize_graphAt,realize_belongs]
  rfl

def groundCSEvalF (U : Fin n) : Code n := groundReindex
  (allQ (allQ (allQ (impQ (belongsF 1 0) (impQ (belongsF 2 0) (impQ (graphAtF 1 2 3)
    (allQ (impQ (functionOnF 1 4) (belongsF 3 0)))))))) ⊓
   allQ (allQ (allQ (impQ (belongsF 1 0) (impQ (pairCodeF 1 2 3)
    (belongsF 2 0 ⊓ belongsF 3 0)))))) ![U]

theorem realize_groundCSEval (U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCSEvalF U).Realize a v ↔ groundCSEval (v U) := by
  simp only [groundCSEvalF,realize_groundReindex,groundCSEval,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_pairCode,realize_functionOn,realize_belongs]
  rfl

def groundCSReadCode (P R t w g d E A U : M) : Prop :=
  ∃ V c e a b, (∀ L, belongs L V ↔ belongs L U ∧ groundSlalom w g L) ∧
    checkedName P t w c ∧ checkedName P t d e ∧ checkedName P t E a ∧ checkedName P t V b ∧
    ∀ q, belongs q P → groundMasterOn P R U q →
      ∀ y, belongs y A → belongs y U → groundName P y →
        groundForces P R groundCSGenericReadF q ![c,e,a,b,y]

def groundCSReadCodeF (P R t w g d E A U : Fin n) : Code n := groundReindex
  (exQ (exQ (exQ (exQ (exQ
    (allQ (iffQ (belongsF 14 9) (belongsF 14 8 ⊓ groundSlalomF 3 4 14)) ⊓
    (checkedNameF 0 2 3 10 ⊓ (checkedNameF 0 2 5 11 ⊓
    (checkedNameF 0 2 6 12 ⊓ (checkedNameF 0 2 9 13 ⊓
    allQ (impQ (belongsF 14 0) (impQ (groundMasterOnF 0 1 8 14)
    (allQ (impQ (belongsF 15 7) (impQ (belongsF 15 8) (impQ (groundNameF 0 15)
      (groundForcesF groundCSGenericReadF 0 1 14 ![10,11,12,13,15])))))))))))))))))
      ![P,R,t,w,g,d,E,A,U]

theorem realize_groundCSReadCode (P R t w g d E A U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCSReadCodeF P R t w g d E A U).Realize a v ↔
      groundCSReadCode (v P) (v R) (v t) (v w) (v g) (v d) (v E) (v A) (v U) := by
  simp only [groundCSReadCodeF,realize_groundReindex,groundCSReadCode,allQ,impQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_groundSlalom,
    realize_groundMasterOn,realize_checkedName,realize_groundName,realize_groundForces,
    realize_belongs]
  have eq (V c e a b q y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (v ∘ ![P,R,t,w,g,d,E,A,U]) V) c) e) a) b) q) y ∘ ![(10 : Fin 16),11,12,13,15]
        = ![c,e,a,b,y] := by
    funext j; fin_cases j <;> rfl
  simp only [eq]
  rfl

variable [M ⊨ ZFC.theory] [Countable M]

theorem forcingOrder.cs_read_code (ho : forcingOrder P R t) (w g d E A U : M) :
    groundCSReadCode P R t w g d E A U ↔ groundCSRead ho w g d E A U := by
  let v (V : M) (Y : GroundName P) : Fin 5 → GroundName P :=
    ![ho.check w,ho.check d,ho.check E,ho.check V,Y]
  have eq (V : M) (Y : GroundName P) : Subtype.val ∘ v V Y =
      ![(ho.check w).val,(ho.check d).val,(ho.check E).val,(ho.check V).val,Y.val] := by
    funext j; fin_cases j <;> rfl
  constructor
  · rintro ⟨V,c,e,a,b,hV,hc,he,ha,hb,h⟩ q hq Y hyA hyU G hG hqG hy
    obtain rfl := hc.unique (ho.checked w)
    obtain rfl := he.unique (ho.checked d)
    obtain rfl := ha.unique (ho.checked E)
    obtain rfl := hb.unique (ho.checked V)
    have hf := h q (hG.domain hqG) hq Y.val hyA hyU Y.property
    rw [← eq V Y] at hf
    have ht : groundCSGenericRead (hG.embed ho w) (hG.embed ho d) (hG.embed ho E)
        (hG.embed ho V) (hG.interpret ho.preorder Y) :=
      (realize_groundCSGenericRead _ _).mp
        ((groundForces_iff_generics ho.preorder (hG.domain hqG) _ (v V Y)).mp hf G hG hqG)
    obtain ⟨L,hL,hL'⟩ := ht hy
    obtain ⟨L,hL0,rfl⟩ := (hG.belongs_embed_iff ho L V).mp hL
    obtain ⟨hLu,hLs⟩ := (hV L).mp hL0
    refine ⟨L,hLu,hLs,?_⟩
    intro i b hi hb k hk W hW X Z Q hX hZ hQ
    exact hL' _ _ ((hG.embed_mem ho i w).mpr hi) ((hG.embed_graph ho d i b).mpr hb)
      _ ((hG.embed_mem ho k b).mpr hk) W hW _ Z _
      ((hG.embed_graph ho E i X).mpr hX) hZ ((hG.embed_graph ho L i Q).mpr hQ)
  · intro h
    obtain ⟨V,hV⟩ := ground_separate U (groundSlalomF 0 1 2) ![w,g]
    simp only [realize_groundSlalom] at hV
    change ∀ L, belongs L V ↔ belongs L U ∧ groundSlalom w g L at hV
    refine ⟨V,_,_,_,_,hV,ho.checked w,ho.checked d,ho.checked E,ho.checked V,?_⟩
    intro q hqP hq y hyA hyU hyN
    let Y : GroundName P := ⟨y,hyN⟩
    rw [← eq V Y]
    apply (groundForces_iff_generics ho.preorder hqP _ (v V Y)).mpr
    intro G hG hqG
    apply (realize_groundCSGenericRead _ _).mpr
    change groundCSGenericRead (hG.embed ho w) (hG.embed ho d) (hG.embed ho E)
      (hG.embed ho V) (hG.interpret ho.preorder Y)
    intro hy
    obtain ⟨L,hLu,hLs,hL⟩ := h q hq Y hyA hyU G hG hqG hy
    refine ⟨_,(hG.embed_mem ho L V).mpr ((hV L).mpr ⟨hLu,hLs⟩),?_⟩
    intro i b hi hb k hk W hW X Z Q hX hZ hQ
    obtain ⟨i,b,hb0,rfl,rfl⟩ := (hG.graph_embed_iff ho d i b).mp hb
    obtain ⟨k,hk0,rfl⟩ := (hG.belongs_embed_iff ho k b).mp hk
    obtain ⟨j,X,hX0,ej,rfl⟩ := (hG.graph_embed_iff ho E _ X).mp hX
    obtain rfl := hG.embed_injective ho ej
    obtain ⟨j,Q,hQ0,ej,rfl⟩ := (hG.graph_embed_iff ho L _ Q).mp hQ
    obtain rfl := hG.embed_injective ho ej
    exact hL i b ((hG.embed_mem ho i w).mp hi) hb0 k hk0 W hW X Z Q hX0 hZ hQ0

end Michael.Internal
