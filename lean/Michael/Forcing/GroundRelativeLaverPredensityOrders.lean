module

public import Michael.Forcing.GroundRelativeLaverPredensityBankLocal

/-!
# Preserving a captured interpretation over arbitrary projected orders

This is the local transition without any assumption that the orders are
literal history layers of the current model. In particular the proof
may be used *inside* a generic extension, for the active quotients.
No realization of threads as mixed histories is asserted here.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {τ σ c e H X J D F n E K X₀ F₀ J₀ V Y m' T X' : M}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}

theorem groundWordTables.advance_orders [Countable M]
    (old : groundWordTables ho π S L w b B W X₀ F₀ J₀)
    (family : groundWordTables hz σ S L w b B W X F J)
    (hw : omegaSet w) (hl : preorderOn S L) (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ i V, graphAt E i V → groundPossibilities L b B W i V)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (hV : groundThread P R π Y V) (hpre : groundProjectedPredense R π Y p)
    (hu : ∀ a x, graphAt R a p → graphAt V a x → belongs x U)
    (hfit : ∀ a x, graphAt R a p → graphAt V a x → groundWordFits w B R J₀ H a x)
    (hn : belongs n w) (hK : graphAt H n K) (hd : isSubset D S)
    (bank : groundWordBank P R c w L b B W σ Z τ J D m' m π X₀ F₀ X' T)
    (hX' : groundProduct X' S Q) (hcut : groundLaverCutoffs w m' m)
    (hU : groundCSEval U) (hwU : isSubset w U) (hA : transitiveSet A)
    (hta : belongs T A) (hT : belongs T U)
    (hcapt : ∀ f, belongs f U → groundWordCaptureAt P R c w X' f U)
    (hsel : groundWordTailSelect ho w m' m E A U H) :
    ∃ q Y' V', graphAt τ q p ∧ groundMasterOn Q Z U q ∧ isSubset Y' S ∧ isSubset Y' U ∧
      groundProjectedPredense Z σ Y' q ∧ groundThread Q Z σ Y' V' ∧
      (∀ y, belongs y Y' → ∃ z, belongs z K ∧ groundRowBelow L b B W n y z) ∧
      (∀ d y, graphAt Z d q → graphAt V' d y → groundWordFits w B Z J H d y) ∧
      ∀ d y a, graphAt Z d q → graphAt V' d y → graphAt τ d a →
        ∃ x, graphAt V a x ∧ graphAt L y x := by
  obtain ⟨I,hI⟩ := ho.filter_name
  have pick := bank.pick_local old hπ hX' hcut hU hwU hA hta hT hcapt hsel hn I hI p hp hm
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
  obtain ⟨q,Y',V',hqp,hq,hys,hyu,hpre',ht',hrange,hcone⟩ :=
    hposs.transport hgds ho.preorder hz.preorder hτ hadv hp hm hV hpre
  refine ⟨q,Y',V',hqp,hq,hys,hyu,hpre',ht',?_,?_,?_⟩
  · intro y hy
    obtain ⟨c,t,hyt⟩ := hrange y hy
    exact hrow c y t hyt
  · intro d y hdq hdy
    obtain ⟨a,_,hda,_⟩ := hτ.graph.2 d (hz.2.1 _ _ hdq).1
    obtain ⟨c,t,hyt,hdt,hac⟩ := (hcone d y a hdq hdy hda).1
    exact hsafe c y t hyt d a hda hdt hac
  · exact fun d y a hdq hdy hda => (hcone d y a hdq hdy hda).2

end Michael.Internal
