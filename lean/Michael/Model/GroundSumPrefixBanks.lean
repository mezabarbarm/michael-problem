module

public import Michael.Forcing.GroundPrefixBanks
public import Michael.Forcing.GroundRelativeLaverPredensityCutCapture
public import Michael.Model.GroundSumLocalSmallBank

/-!
# Reading the internal families at the two cuts used by a step

All choices of names are made before choosing the hull. Membership
in the model of the test names follows from transitivity, whereas
membership in the hull follows from closure under evaluation.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w γ S L b B W d m F G i j U Y Y' D K κ E g M₀ J f : M}

def groundPrefixAdvances (T C w γ U : M) : Prop :=
  ∀ i j, belongs i j → belongs j γ → belongs i U → belongs j U →
    ∀ P R Q Z τ, groundLayer T C w i P R → groundLayer T C w j Q Z →
      groundHistoryProjection τ Q P i → groundLocalAdvance P R Q Z τ U

def groundPrefixReads (T C w γ g d E M₀ U : M) : Prop :=
  ∀ i, belongs i γ → belongs i U →
    ∀ P R, groundLayer T C w i P R →
      ∃ t, groundBlank t i ∧ ∃ ho : forcingOrder P R t, groundCSRead ho w g d E M₀ U

variable [Countable M]

theorem groundPrefixBanks.small_bank (banks : groundPrefixBanks T C w γ S L b B W d m F G)
    (sys : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L)
    (hF : functionOn F γ) (hf : ∀ i Y, graphAt F i Y → groundPrefixAt T C w S L b B W i Y)
    (hD : isSubset γ D) (hcapt : groundWordCutCapture T C w D S U)
    (hM : transitiveSet M₀) (hGM : belongs G M₀) (hGU : belongs G U) (hU : groundCSEval U)
    (hread : groundPrefixReads T C w γ g d E M₀ U) (hadv : groundPrefixAdvances T C w γ U)
    (hij : belongs i j) (hiU : belongs i U) (hjU : belongs j U)
    (hiY : graphAt F i Y) (hjY : graphAt F j Y') :
    groundLaverSmallBank T C w U S L b B W E g d m i j Y Y' := by
  intro P R π hP hπ
  have hi := hF.domain hiY
  have hj := hF.domain hjY
  obtain ⟨D',hD',_⟩ := banks.1.entry hi
  obtain ⟨hr,hentry⟩ := banks.2 _ _ hD'
  obtain ⟨V,hV,_⟩ := hr.entry hj
  have hVU := hU.1 D' j V (hU.1 G i D' hGU hiU hD' γ banks.1) hjU hV γ hr
  have hVM := hM.graph_value (hM.graph_value hGM hD') hV
  obtain ⟨Y₀,Y₁,P',R',c,π',A,N,Q,Z,σ,τ,X,hY₀,hY₁,hP',hc,ho,hπ',hwords,hQ,hσ,hτ,hX,hbank⟩ :=
    hentry j V hV hij
  obtain rfl := hF.single hY₀ hiY
  obtain rfl := hF.single hY₁ hjY
  obtain ⟨rfl,rfl⟩ := hP'.unique hP
  obtain rfl := (ground_history_projection hS.1 hP'.1 (hγ.1 i hi)).unique hπ' hπ
  have hp := sys.restrict (hγ.member hi) hγκ (hγ.1 i hi) hP' hS hπ'
  have old := (groundPrefixWords.iff ho hp hl).mp hwords
  obtain ⟨e,A',N',hz,_,family⟩ := (hf _ _ hY₁).tables sys.omega hγ hγκ hj sys.alphabet sys.rules
    hS hl hQ hσ
  obtain ⟨t,ht,_,hcs⟩ := hread i hi hiU _ _ hP'
  obtain rfl := (ground_blank i).unique ht hc
  exact ⟨Q,Z,σ,τ,_,e,A,A',N,N',S,X,V,M₀,ho,hz,hQ,hσ,hτ,
    hadv i j hij hj hiU hjU _ _ _ _ _ hP' hQ hτ,old,family,fun _ h => h,hX,hM,hVM,hVU,hbank,
    hcapt i (hD _ hi) hiU j (hD _ hj) hjU _ _ hP' Q hQ.1 _ hc ho X hX,hcs⟩

theorem groundPrefixBanks.capture (banks : groundPrefixBanks T C w γ S L b B W d m F G)
    (sys : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L) (hb : belongs b S)
    (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ n A, graphAt E n A → groundPossibilities L b B W n A)
    (hj : functionGraph J w γ)
    (hpos : ∀ e j, isEmptySet e → graphAt J e j → belongs e j)
    (hinc : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j)
    (hco : ∀ k, belongs k γ → ∃ n i, graphAt J n i ∧ belongs k i)
    (hF : functionOn F γ) (hwords : ∀ i Y, graphAt F i Y → groundPrefixAt T C w S L b B W i Y)
    (hwU : isSubset w U) (hbU : belongs b U) (hJU : belongs J U)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hD : isSubset γ D) (hcapt : groundWordCutCapture T C w D S U)
    (hM : transitiveSet M₀) (hGM : belongs G M₀) (hGU : belongs G U) (hU : groundCSEval U)
    (hread : groundPrefixReads T C w γ g d E M₀ U) (hadv : groundPrefixAdvances T C w γ U) :
    ∃ q, graphAt L q b ∧ groundThinRows L q w B W f := by
  have hj' : functionOn J w := ⟨γ,hj⟩
  apply groundLaverSmallBank.capture (d := d) sys hγ hγκ hS hl hb ht hE he
    hj hpos hinc hco hF hwU hbU sys.small hU hf hg hfg hd hm
  · obtain ⟨e,hew,he₀⟩ := sys.omega.1.1
    obtain ⟨j,hj₀,_⟩ := hj'.entry hew
    have heγ := hγ.1 j (hj.value hew hj₀) e (hpos e j he₀ hj₀)
    obtain ⟨Y,hY,_⟩ := hF.entry heγ
    obtain ⟨P,R,c,π,A,N,hP,_,ho,hπ,hs⟩ := hwords e Y hY
    have hp := sys.restrict (hγ.member heγ) hγκ (hγ.1 e heγ) hP hS hπ
    exact ⟨e,P,R,π,c,A,N,Y,ho,he₀,hP,hπ,hY,(groundPrefixWords.iff ho hp hl).mp hs⟩
  · intro n i j Y Y' hn hjn hpre hiY hjY
    have hjU := hU.1 J n j hJU (hwU n hn) hjn w hj'
    have hpair : belongs i j ∧ belongs i U := by
      rcases hpre with ⟨h0,rfl⟩|⟨r,hr,hri⟩
      · exact ⟨hpos _ _ h0 hjn,hwU _ hn⟩
      · exact ⟨hinc _ _ _ _ hr hri hjn,hU.1 J r i hJU (hwU _ (hj'.domain hri)) hri w hj'⟩
    exact banks.small_bank sys hγ hγκ hS hl hF hwords hD hcapt hM hGM hGU hU hread hadv
      hpair.1 hpair.2 hjU hiY hjY

end Michael.Internal

