module

public import Michael.Forcing.GroundCSLaverEnvelope

/-!
# A name for the diagonal of an entire sequence of candidate lists

One name N is chosen for each raw name Y before the generic is known.
Only in generics in which Y is a valid sequence of narrow slaloms does
the diagonal specification place a constraint on N.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M]
variable {w f g h d m U A S B E D p q P R t H : M}

def groundCSLists (w d F : M) : Prop :=
  functionOn F w ∧ ∀ k S, graphAt F k S → groundSlalom w d S

def groundCSDiag (w d h F N : M) : Prop :=
  groundCSLists w d F → groundSlalom w h N ∧
    ∀ i D b, graphAt N i D → graphAt d i b →
      ∀ y, belongs y D ↔ ∃ k, belongs k b ∧
        ∃ S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X

def groundCSDiagF : Code 5 :=
  impQ (functionOnF 3 0 ⊓ allQ (allQ (impQ (graphAtF 3 5 6) (groundSlalomF 0 1 6))))
    (groundSlalomF 0 2 4 ⊓ allQ (allQ (allQ (impQ (graphAtF 4 5 6)
      (impQ (graphAtF 1 5 7) (allQ (iffQ (belongsF 8 6) (exQ (belongsF 9 7 ⊓
        exQ (exQ (graphAtF 3 9 10 ⊓ (graphAtF 10 5 11 ⊓ belongsF 8 11))))))))))))

theorem realize_groundCSDiag (a : Empty → M) (v : Fin 5 → M) :
    groundCSDiagF.Realize a v ↔ groundCSDiag (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp only [groundCSDiagF,groundCSDiag,groundCSLists,allQ,impQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_groundSlalom,
    realize_functionOn,realize_graphAt,realize_belongs]
  rfl

variable [M ⊨ ZFC.theory]

theorem GroundGeneric.cs_diagonal {G : Set M} (hG : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w)
    (hh : groundWidth w h) (hd : groundWidth w d)
    (hsq : ∀ i a b, graphAt h i a → graphAt d i b →
      ∀ W, groundProduct W b b → embeds W a)
    (F : hG.Extension ho.preorder) :
    ∃ N, groundCSDiag (hG.embed ho w) (hG.embed ho d) (hG.embed ho h) F N := by
  let _ := hG.zfc ho
  by_cases e : groundCSLists (hG.embed ho w) (hG.embed ho d) F
  · obtain ⟨N,hN⟩ := groundSlalom.diagonal (hG.embed_omega ho hw)
      (hG.embed_width ho hh) (hG.embed_width ho hd) (by
        intro i a b ha hb W hW
        obtain ⟨i,a,ha',rfl,rfl⟩ := (hG.graph_embed_iff ho h i a).mp ha
        obtain ⟨j,b,hb',e,rfl⟩ := (hG.graph_embed_iff ho d _ b).mp hb
        obtain rfl := hG.embed_injective ho e
        obtain ⟨T,hT,_⟩ := ground_product b b
        rw [(ground_product _ _).unique hW (hG.embed_product ho hT)]
        exact hG.embed_embeds ho (hsq _ _ _ ha' hb' T hT)) e.1 e.2
    exact ⟨N,fun _ => hN⟩
  · exact ⟨F,fun h => (e h).elim⟩

variable [Countable M]

theorem forcingOrder.cs_diagonal_name (ho : forcingOrder P R t) (hw : omegaSet w)
    (hh : groundWidth w h) (hd : groundWidth w d)
    (hsq : ∀ i a b, graphAt h i a → graphAt d i b →
      ∀ W, groundProduct W b b → embeds W a) (Y : GroundName P) :
    ∃ N : GroundName P, ∀ (G : Set M) (hG : GroundGeneric P R G),
      groundCSDiag (hG.embed ho w) (hG.embed ho d) (hG.embed ho h)
        (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  let v : Fin 4 → GroundName P := ![ho.check w,ho.check d,ho.check h,Y]
  obtain ⟨N,hN⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 groundCSDiagF v (by
    intro G hG _
    simp only [realize_groundCSDiag]
    exact hG.cs_diagonal ho hw hh hd hsq (hG.interpret ho.preorder Y))
  exact ⟨N,fun G hG => (realize_groundCSDiag _ _).mp (hN G hG (hG.top_mem ho))⟩

def groundCSDiagMapF : Code 8 :=
  groundNameF 0 7 ⊓ groundForcesF groundCSDiagF 0 1 2 ![3,4,5,6,7]

theorem forcingOrder.cs_diagonal_map_iff (ho : forcingOrder P R t) (w d h : M)
    (Y : GroundName P) (x : M) :
    groundCSDiagMapF.Realize default
      (Fin.snoc (Fin.snoc ![P,R,t,(ho.check w).val,(ho.check d).val,(ho.check h).val]
        Y.val) x) ↔
    ∃ N : GroundName P, N.val = x ∧ ∀ (G : Set M) (hG : GroundGeneric P R G),
      groundCSDiag (hG.embed ho w) (hG.embed ho d) (hG.embed ho h)
        (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  let v : Fin 6 → M := ![P,R,t,(ho.check w).val,(ho.check d).val,(ho.check h).val]
  let u (N : GroundName P) : Fin 5 → GroundName P := ![ho.check w,ho.check d,ho.check h,Y,N]
  have eq (N : GroundName P) :
      Fin.snoc (Fin.snoc v Y.val) N.val ∘ ![(3 : Fin 8),4,5,6,7] = Subtype.val ∘ u N := by
    funext j; fin_cases j <;> rfl
  change groundCSDiagMapF.Realize default (Fin.snoc (Fin.snoc v Y.val) x) ↔ _
  simp only [groundCSDiagMapF,BoundedFormula.realize_inf,realize_groundName,realize_groundForces]
  change (groundName P x ∧ groundForces P R groundCSDiagF t
    (Fin.snoc (Fin.snoc v Y.val) x ∘ ![(3 : Fin 8),4,5,6,7])) ↔ _
  constructor
  · rintro ⟨hx,h⟩
    rw [eq ⟨x,hx⟩] at h
    refine ⟨⟨x,hx⟩,rfl,?_⟩
    intro G hG
    exact (realize_groundCSDiag _ _).mp
      ((groundForces_iff_generics ho.preorder ho.2.2.2.1 _ (u ⟨x,hx⟩)).mp h G hG (hG.top_mem ho))
  · rintro ⟨N,rfl,h⟩
    refine ⟨N.property,?_⟩
    rw [eq N]
    exact (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ (u N)).mpr
      (fun G hG _ => (realize_groundCSDiag _ _).mpr (h G hG))

theorem forcingOrder.cs_diagonal_map (ho : forcingOrder P R t) (hw : omegaSet w)
    (hh : groundWidth w h) (hd : groundWidth w d)
    (hsq : ∀ i a b, graphAt h i a → graphAt d i b →
      ∀ W, groundProduct W b b → embeds W a) (A : M) :
    ∃ F D, functionOn F D ∧ (∀ y, belongs y D ↔ belongs y A ∧ groundName P y) ∧
      ∀ Y : GroundName P, belongs Y.val A →
        ∃ N : GroundName P, graphAt F Y.val N.val ∧ ∀ (G : Set M) (hG : GroundGeneric P R G),
          groundCSDiag (hG.embed ho w) (hG.embed ho d) (hG.embed ho h)
            (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  obtain ⟨D,hD⟩ := ground_separate A (groundNameF 0 1) ![P]
  simp only [realize_groundName] at hD
  change ∀ y, belongs y D ↔ belongs y A ∧ groundName P y at hD
  obtain ⟨F,hF,he⟩ := ground_uniformize D groundCSDiagMapF
    ![P,R,t,(ho.check w).val,(ho.check d).val,(ho.check h).val] (by
      intro y hy
      let Y : GroundName P := ⟨y,((hD y).mp hy).2⟩
      obtain ⟨N,hN⟩ := ho.cs_diagonal_name hw hh hd hsq Y
      exact ⟨N.val,(ho.cs_diagonal_map_iff w d h Y N.val).mpr ⟨N,rfl,hN⟩⟩)
  refine ⟨F,D,hF,hD,?_⟩
  intro Y hy
  obtain ⟨x,hx,_⟩ := hF.entry ((hD Y.val).mpr ⟨hy,Y.property⟩)
  obtain ⟨N,rfl,hN⟩ := (ho.cs_diagonal_map_iff w d h Y x).mp (he _ _ hx)
  exact ⟨N,hx,hN⟩

end Michael.Internal
