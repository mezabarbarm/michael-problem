module

public import Michael.Forcing.GroundRelativeLaverTableNormalize

/-! # Internal choice of normalized indices over a set of raw names

The source set A need not consist of names. The resulting function
is defined on its subset made up of codes of P-names. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}


variable {B C D N V F p q : M}

/-- Parameters P,R,t, check w, check g, check X, check E, f,g,E,I, raw name y, index x. -/
def groundLaverNormalizeF : Code 13 :=
  belongsF 12 10 ⊓ exQ (groundLaverIndexF 12 7 8 9 13 ⊓
    (groundNameF 0 13 ⊓ groundForcesF groundLaverClipSpecF 0 1 2 ![3,4,5,6,11,13]))

variable [M ⊨ ZFC.theory] [Countable M]

theorem forcingOrder.normalize_iff (ho : forcingOrder P R t) (w g X E f I : M)
    (Y : GroundName P) (x : M) :
    groundLaverNormalizeF.Realize default
        (Fin.snoc (Fin.snoc ![P,R,t,(ho.check w).val,(ho.check g).val,(ho.check X).val,
          (ho.check E).val,f,g,E,I] Y.val) x) ↔
      belongs x I ∧ ∃ N : GroundName P, groundLaverIndex x f g E N.val ∧
        ∀ (G : Set M) (hG : GroundGeneric P R G), groundLaverClipSpec
          (hG.embed ho w) (hG.embed ho g) (hG.embed ho X) (hG.embed ho E)
          (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  let v : Fin 11 → M := ![P,R,t,(ho.check w).val,(ho.check g).val,(ho.check X).val,
          (ho.check E).val,f,g,E,I]
  let u (N : GroundName P) : Fin 6 → GroundName P :=
    ![ho.check w,ho.check g,ho.check X,ho.check E,Y,N]
  have eq (N : GroundName P) :
      Fin.snoc (Fin.snoc (Fin.snoc v Y.val) x) N.val ∘ ![(3 : Fin 14),4,5,6,11,13] =
        Subtype.val ∘ u N := by
    funext j; fin_cases j <;> rfl
  change groundLaverNormalizeF.Realize default (Fin.snoc (Fin.snoc v Y.val) x) ↔ _
  simp only [groundLaverNormalizeF,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_groundLaverIndex,realize_groundName,realize_groundForces]
  change (belongs x I ∧ ∃ n, groundLaverIndex x f g E n ∧ groundName P n ∧
    groundForces P R groundLaverClipSpecF t
      (Fin.snoc (Fin.snoc (Fin.snoc v Y.val) x) n ∘ ![(3 : Fin 14),4,5,6,11,13])) ↔ _
  constructor
  · rintro ⟨hi,n,hx,hn,h⟩
    rw [eq ⟨n,hn⟩] at h
    refine ⟨hi,⟨n,hn⟩,hx,?_⟩
    intro G hG
    exact (realize_groundLaverClipSpec _ _).mp
      ((groundForces_iff_generics ho.preorder ho.2.2.2.1 _ (u ⟨n,hn⟩)).mp h G hG (hG.top_mem ho))
  · rintro ⟨hi,N,hx,h⟩
    refine ⟨hi,N.val,hx,N.property,?_⟩
    rw [eq N]
    exact (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ (u N)).mpr
      (fun G hG _ => (realize_groundLaverClipSpec _ _).mpr (h G hG))

theorem groundLaverCarrier.normalizer (h : groundLaverCarrier P t w B C X I)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hf : groundWidth w f) (hg : groundWidth w g) (A : M) :
    ∃ F D, functionOn F D ∧ ∀ Y : GroundName P, belongs Y.val A →
      ∃ x, graphAt F Y.val x ∧ belongs x I ∧ ∃ N : GroundName P, groundLaverIndex x f g E N.val ∧
        ∀ (G : Set M) (hG : GroundGeneric P R G),
          groundLaverClipSpec (hG.embed ho w) (hG.embed ho g) (hG.embed ho X) (hG.embed ho E)
            (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  obtain ⟨D,hD⟩ := ground_separate A (groundNameF 0 1) ![P]
  simp only [realize_groundName] at hD
  change ∀ y, belongs y D ↔ belongs y A ∧ groundName P y at hD
  obtain ⟨F,hF,he⟩ := ground_uniformize D groundLaverNormalizeF
    ![P,R,t,(ho.check w).val,(ho.check g).val,(ho.check X).val,(ho.check E).val,f,g,E,I] (by
      intro y hy
      let Y : GroundName P := ⟨y,((hD y).mp hy).2⟩
      obtain ⟨x,hx⟩ := h.normalize ho hw hE hf hg Y
      exact ⟨x,(ho.normalize_iff w g X E f I Y x).mpr hx⟩)
  refine ⟨F,D,hF,?_⟩
  intro Y hy
  obtain ⟨x,hx,_⟩ := hF.entry ((hD Y.val).mpr ⟨hy,Y.property⟩)
  exact ⟨x,hx,(ho.normalize_iff w g X E f I Y x).mp (he _ _ hx)⟩

end Michael.Internal
