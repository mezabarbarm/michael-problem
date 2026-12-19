module

public import Michael.Model.GroundSumLocalBank
public import Michael.Forcing.GroundRelativeLaverPredensityBankLocal

/-!
# The limit bound with a fixed transitive carrier for tested names

The carrier need not include the whole countable hull. In particular,
this version permits one to enlarge the hull construction after the
normalization of the names.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {T C γ J H F f E d n i j Y Y' K κ g : M}

def groundLaverSmallBank (T C w U S L b B W E g d m i j Y Y' : M) : Prop :=
  ∀ P R π, groundLayer T C w i P R → groundHistoryProjection π S P i →
  ∃ Q Z σ τ c e A A' N N' D X V M₀, ∃ ho : forcingOrder P R c, ∃ hz : forcingOrder Q Z e,
    groundLayer T C w j Q Z ∧ groundHistoryProjection σ S Q j ∧
    groundHistoryProjection τ Q P i ∧ groundLocalAdvance P R Q Z τ U ∧
    groundWordTables ho π S L w b B W A N Y ∧
    groundWordTables hz σ S L w b B W A' N' Y' ∧ isSubset D S ∧
    groundProduct X S Q ∧ transitiveSet M₀ ∧ belongs V M₀ ∧ belongs V U ∧
    groundWordBank P R c w L b B W σ Z τ Y' D d m π A N X V ∧
    (∀ z, belongs z U → groundWordCaptureAt P R c w X z U) ∧ groundCSRead ho w g d E M₀ U

variable [Countable M]

theorem groundLaverBlock.of_small_bank
    (bank : groundLaverSmallBank T C w U S L b B W E g d m i j Y Y')
    (hU : groundCSEval U) (hwU : isSubset w U) (hn : belongs n w)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hsel : ∀ P R c (ho : forcingOrder P R c) A, groundCSRead ho w g d E A U →
      groundWordTailSelect ho w d m E A U H)
    (hproj : ∀ P R π, groundLayer T C w i P R → groundHistoryProjection π S P i →
      GroundProjection π S L P R) :
    groundLaverBlock T C w U S L b B W E H d i j n Y Y' := by
  intro P R π hP hπ
  obtain ⟨Q,Z,σ,τ,c,e,A,A',N,N',D,X,V,M₀,ho,hz,hQ,hσ,hτ,hadv,
    old,family,hD,hX,hM,hVM,hV,hbank,hcapt,hcs⟩ := bank P R π hP hπ
  exact ⟨Q,Z,σ,τ,c,e,A,A',N,N',D,ho,hz,hQ,hσ,hτ,hadv,old,family,hD,
    hbank.pick_local old (hproj _ _ _ hP hπ) hX hm hU hwU hM hVM hV hcapt (hsel _ _ _ ho M₀ hcs) hn⟩

theorem groundLaverSmallBank.capture
    (sys : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L) (hb : belongs b S)
    (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ n A, graphAt E n A → groundPossibilities L b B W n A)
    (hj : functionGraph J w γ)
    (hpos : ∀ e j, isEmptySet e → graphAt J e j → belongs e j)
    (hinc : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j)
    (hco : ∀ k, belongs k γ → ∃ n i, graphAt J n i ∧ belongs k i)
    (hF : functionOn F γ)
    (hwU : isSubset w U) (hbU : belongs b U) (hu : embeds U w) (hU : groundCSEval U)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hstart : ∃ e P R π c A N Y, ∃ ho : forcingOrder P R c, isEmptySet e ∧
      groundLayer T C w e P R ∧ groundHistoryProjection π S P e ∧ graphAt F e Y ∧
      groundWordTables ho π S L w b B W A N Y)
    (banks : ∀ n i j Y Y', belongs n w → graphAt J n j →
      (isEmptySet n ∧ i = n ∨ ∃ r, isSuccessor r n ∧ graphAt J r i) →
      graphAt F i Y → graphAt F j Y' → groundLaverSmallBank T C w U S L b B W E g d m i j Y Y') :
    ∃ q, graphAt L q b ∧ groundThinRows L q w B W f := by
  obtain ⟨e,P,R,π,c,A,N,Y,ho,h₀,hP,hπ,hY,old⟩ := hstart
  obtain ⟨H,V,hH,hs,hsel⟩ := old.start h₀ hP hπ hl hb sys.omega hwU hbU hu hf hg hfg
  apply groundLaverBlock.capture (d := d) sys hγ hγκ hS hl hb ht hE he hj hpos hinc hco
    hH hF ⟨e,e,V,Y,h₀,hY,hs⟩
  intro n i j Y Y' hn hj' hprev hi hj''
  apply groundLaverBlock.of_small_bank (banks n i j Y Y' hn hj' hprev hi hj'') hU hwU hn hd hm
    (fun _ _ _ ord A hcs => hsel _ _ _ ord d m E A hd hm hcs)
  intro P' R' π' hP' hπ'
  have hiγ := hF.domain hi
  exact hπ'.projection sys.omega sys.alphabet sys.rules hγκ (hγ.1 i hiγ)
    (hγ.member hiγ).1 hS.1 hP'.1 hS.2 hP'.2

end Michael.Internal
