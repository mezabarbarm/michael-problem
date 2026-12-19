module

public import Michael.Forcing.GroundRelativeLaverPredensityGuards
public import Michael.Forcing.GroundRelativeLaverPredensitySplice

/-!
# Advancing a captured interpretation without losing the invariant

The input for this step is a choice at a cutoff beyond n with a good
tail, in each relevant generic. The choice may vary with the generic;
neither its prefix tag nor the slalom H must belong to the hull. The
new condition has exactly the old prefix, covers row n and satisfies the
same all-letters invariant for the next step.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {τ σ c e d H X J D F n E K T C γ i j X₀ F₀ J₀ V Y : M}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}
variable {G : Set M}

def groundWordPicked (hg : GroundGeneric P R G) (ho : forcingOrder P R c)
    (w L b B W σ Z τ J D U d x n E H : M) (A : GroundName P) (v : hg.Extension ho.preorder) : Prop :=
  ∃ s t l C, belongs s U ∧ belongs t U ∧ belongs n l ∧
    groundWordCandidate (hg.embed ho w) (hg.embed ho L) (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho σ) (hg.embed ho Z) (hg.embed ho τ)
      (hg.embed ho J) (hg.embed ho D) (hg.interpret ho.preorder A) (hg.embed ho d)
      (hg.embed ho x) v (hg.embed ho l) (hg.embed ho s) (hg.embed ho t) C ∧
    ∀ i, belongs i w → ¬ belongs i l → ∀ V Z' K,
      graphAt E i V → graphAt C (hg.embed ho i) Z' → graphAt H i K →
      ∀ y, belongs y (hg.embed ho V) → belongs y Z' → belongs y (hg.embed ho K)

variable [Countable M]

theorem groundWordTables.advance
    (old : groundWordTables ho π S L w b B W X₀ F₀ J₀)
    (family : groundWordTables hz σ S L w b B W X F J)
    (hw : omegaSet w) (hl : preorderOn S L) (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ i V, graphAt E i V → groundPossibilities L b B W i V)
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hσ' : groundHistoryProjection σ S Q j) (hτ' : groundHistoryProjection τ Q P i)
    (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (hV : groundThread P R π Y V) (hpre : groundProjectedPredense R π Y p)
    (hu : ∀ a x, graphAt R a p → graphAt V a x → belongs x U)
    (hfit : ∀ a x, graphAt R a p → graphAt V a x → groundWordFits w B R J₀ H a x)
    (hn : belongs n w) (hK : graphAt H n K) (hd : isSubset D S)
    {I : GroundName P}
    (hI : ∀ (G : Set M) (hg : GroundGeneric P R G) a,
      belongs (hg.embed ho a) (hg.interpret ho.preorder I) ↔ a ∈ G)
    (pick : ∀ x, belongs x U → graphAt L x b → ∀ N : GroundName P, graphAt F₀ x N.val →
      ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
        (∃ a ∈ G, graphAt π x a) →
        groundWordPicked hg ho w L b B W σ Z τ J D U d x n E H I (hg.interpret ho.preorder N)) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (∀ d y, graphAt V' d y → ∃ z, belongs z K ∧ groundRowBelow L b B W n y z) ∧
      (∀ d y, graphAt Z d q → graphAt V' d y → groundWordFits w B Z J H d y) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨A,hA⟩ := ground_word_guards ho.preorder hz.preorder L σ τ U w b B W J H D n K
  obtain ⟨hgds,hrow,hsafe⟩ := hA.sound ho.preorder hz.preorder hτ hd
  have hposs : groundTaggedGuardPossible R L V p A := by
    apply groundTaggedGuardPossible.of_generics ho.preorder
    intro G hg hpg a x hag hax
    obtain ⟨r,hrg,hra,hrp⟩ := hg.directed hag hpg
    have hrx := hV.2.2.1 _ _ _ hax hra
    have hxu := hu r x hrp hrx
    have hf := hfit r x hrp hrx
    have hf' := hf
    obtain ⟨T₀,hxT,_⟩ := hf'
    have hxD := old.tables.domain hxT
    obtain ⟨z,hxz,_⟩ := old.graph.entry hxD
    let N : GroundName P := ⟨z,old.name _ _ hxz⟩
    obtain ⟨u,hxu',hru⟩ := hV.2.1 r x hrx
    have hug := hg.upward hrg hru
    obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
    have hv := old.read x u hxu' N hxz G hg hug _ _ f
    have hgood := hf.read old hπ hl (N := N) hxz hg hrg hxu' hug
    obtain ⟨s,t,l,C,hsU,htU,hnl,hcand,htail⟩ :=
      pick x hxu ((old.dom x).mp hxD) N hxz G hg hpg ⟨u,hug,hxu'⟩
    obtain ⟨hsD,hsx,hs,hleft,k,r',T',hkg,htr,hkr,hsT,hcover⟩ :=
      family.splice hσ hl ht hw hE he hv.1 hgood (hI G hg) hcand htail
    exact ⟨s,t,k,(hA k s t).mpr ⟨hsD,hsU,htU,hs,⟨r',htr,hkr⟩,hleft n hn hnl K hK,
      T',hsT,hcover⟩,hsx,hkg⟩
  exact hposs.advance hgds ho.preorder hz.preorder hS hQ hσ' hτ' hτ hadv hp hm hV hpre
    hrow (groundWordFits w B Z J H) hsafe

end Michael.Internal
