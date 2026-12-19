module

public import Michael.Forcing.GroundLotterySize
public import Michael.Forcing.GroundHistories

/-!
# The index parameters and history levels of the iteration under internal CH

The only hypothesis of the construction is satisfaction of ZFC + CH in
the prescribed structure. Every internal family of at most ω₁ full
histories is supported below some common coordinate of ω₂.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {A w P K κ I C D L H t : M}

structure groundIndexSystem (w P K κ I C : M) : Prop where
  omega : omegaSet w
  powers : powerSet P w
  first : groundHartogs w K
  second : groundHartogs K κ
  intoPowers : embeds K P
  intoFirst : embeds P K
  firstRegular : groundRegularCardinal K
  secondRegular : groundRegularCardinal κ
  size : groundIndexSize K
  tags : groundOption I K
  tagBound : embeds I K
  alphabet : groundAlphabet κ K C

variable [M ⊨ ZFC.theory]

theorem groundHartogs.bound_subset (h : groundHartogs K κ) (hK : groundIndexSize K)
    (ha : embeds A K) (hs : isSubset A κ) : ∃ i, belongs i κ ∧ isSubset A i := by
  obtain ⟨B,F,hF,he⟩ := ground_function A (sameF 0 1) (default : Fin 0 → M) (by
    intro x _
    simp only [realize_same]
    exact ⟨x,rfl,fun _ e => e.symm⟩)
  simp only [realize_same] at he
  have sub : isSubset B κ := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hF.2 _ hy
    have eq : x = y := (he x hx y).mp hxy
    exact eq ▸ hs x hx
  obtain ⟨i,hi,hb⟩ := h.bounded hK ha (hF.1.widen sub)
  exact ⟨i,hi,fun x hx => hb x x ((he x hx x).mpr rfl)⟩

theorem groundIndexSystem.small_supports (h : groundIndexSystem w P K κ I C)
    (ha : embeds A K) (hh : ∀ f, belongs f A → groundHistory f κ C w) :
    ∃ D, embeds D K ∧ isSubset D κ ∧
      ∀ j, belongs j D ↔ ∃ f, belongs f A ∧ groundActive f j := by
  let φ : Code 3 := groundSupportF 2 1 0
  have hφ (f S : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ] f) S) ↔ groundSupport S f κ :=
    realize_groundSupport _ _ _ _ _
  obtain ⟨Y,F,hF,hf⟩ := ground_function A φ ![κ] (by
    intro f _
    simp only [hφ]
    exact ground_support f κ)
  simp only [hφ] at hf
  obtain ⟨D,hD⟩ := ground_union Y
  have he (j : M) : belongs j D ↔ ∃ f, belongs f A ∧ groundActive f j := by
    rw [hD j]
    constructor
    · rintro ⟨S,hS,hj⟩
      obtain ⟨f,hfa,hfs⟩ := hF.2 S hS
      exact ⟨f,hfa,((((hf f hfa S).mp hfs) j).mp hj).2⟩
    · rintro ⟨f,hfa,hj⟩
      obtain ⟨S,hS,hfs,_⟩ := hF.1.2 f hfa
      obtain ⟨x,hx,hn⟩ := hj
      exact ⟨S,hS,(((hf f hfa S).mp hfs) j).mpr
        ⟨(hh _ hfa).1.1.domain hx,x,hx,hn⟩⟩
  have sub : isSubset D κ := by
    intro j hj
    obtain ⟨f,hfa,x,hx,_⟩ := (he j).mp hj
    exact (hh _ hfa).1.1.domain hx
  refine ⟨D,?_,sub,he⟩
  refine h.size.union ha (show functionOn F A from ⟨Y,hF.1⟩) ?_ ?_
  · intro f hfa S hfs
    obtain ⟨T,hT,ht⟩ := (hh f hfa).2
    have eq : S = T :=
      extensionality fun j => (((hf f hfa S).mp hfs) j).trans (hT j).symm
    subst T
    exact ht.weaken (h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal))
  · intro j hj
    obtain ⟨S,hS,hjs⟩ := (hD j).mp hj
    obtain ⟨f,hfa,hfs⟩ := hF.2 S hS
    exact ⟨f,hfa,S,hfs,hjs⟩

/-- A common strict bound for all nonblank coordinates in a small family. -/
theorem groundIndexSystem.bound_supports (h : groundIndexSystem w P K κ I C)
    (ha : embeds A K) (hh : ∀ f, belongs f A → groundHistory f κ C w) :
    ∃ i, belongs i κ ∧ ∀ f, belongs f A → ∀ j, groundActive f j → belongs j i := by
  obtain ⟨D,hd,hs,he⟩ := h.small_supports ha hh
  obtain ⟨i,hi,hb⟩ := h.second.bound_subset h.size hd hs
  exact ⟨i,hi,fun f hf j hj => hb j ((he j).mpr ⟨f,hf,hj⟩)⟩

theorem groundIndexSystem.lottery (h : groundIndexSystem w P K κ I C)
    {F : M} (hF : functionOn F I) (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A K) :
    ∃ S T e, groundSigma S I F ∧ groundOption T S ∧ injectiveGraph e T K :=
  h.size.lottery h.tagBound hF hc

omit [M ⊨ ZFC.theory] in
theorem ground_ch_index_system (h : M ⊨ zfcCH) :
    ∃ w P K κ I C : M, groundIndexSystem w P K κ I C := by
  obtain ⟨hz,hch⟩ := (model_zfcCH_iff M).mp h
  let : M ⊨ ZFC.theory := hz
  obtain ⟨w,P,K,κ,hw,hP,hK,hκ,hkp,hpk⟩ := ground_ch_cardinals hch
  have hs := hK.indexSize hw hP hkp hpk
  obtain ⟨I,hi,_⟩ := ground_option K
  obtain ⟨C,hC,_⟩ := ground_alphabet κ K hκ.cardinal.1
  exact ⟨w,P,K,κ,I,C,hw,hP,hK,hκ,hkp,hpk,hK.regular hw.indexSize,hκ.regular hs,
    hs,hi,hs.option (embeds.refl K) hi,hC⟩

omit [M ⊨ ZFC.theory] in
/-- Simultaneous construction of the two regular cardinals, indices,
alphabet, levels, full carrier and blank history in a specified base. -/
theorem ground_ch_history_system (h : M ⊨ zfcCH) :
    ∃ w P K κ I C D L H t : M, groundIndexSystem w P K κ I C ∧ isSuccessor κ D ∧
      groundHistoryLevels L D C w ∧ graphAt L κ H ∧ groundHistories H κ C w ∧
      belongs t H ∧ groundBlank t κ ∧
      ∀ A, isSubset A H → embeds A K →
        ∃ i, belongs i κ ∧ ∀ f, belongs f A → ∀ j, groundActive f j → belongs j i := by
  obtain ⟨w,P,K,κ,I,C,hS⟩ := ground_ch_index_system h
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp h).1
  obtain ⟨D,hD,L,hL,_⟩ := hS.alphabet.levels hS.second.cardinal.1 w
  obtain ⟨H,hH,_⟩ := hL.1.entry ((hD κ).mpr (.inr rfl))
  obtain ⟨t,⟨ht,hb⟩,_⟩ := hS.alphabet.blankHistory (show isSubset κ κ from fun _ hx => hx) w
  have hh := hL.2 κ H hH
  exact ⟨w,P,K,κ,I,C,D,L,H,t,hS,hD,hL,hH,hh,(hh t).mpr ht,hb,
    fun A ha hsmall => hS.bound_supports hsmall (fun f hf => (hh f).mp (ha f hf))⟩

end Michael.Internal
