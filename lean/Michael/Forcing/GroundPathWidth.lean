module

public import Michael.Forcing.GroundWidth
public import Michael.Forcing.GroundFunctions

/-!
# A width budget for finite paths

At a threshold b there are only finitely many paths with length and
entries strictly less than b. Choose b slowly enough that all these
paths fit in the prescribed width. This avoids arithmetic coding of
paths or assumptions about the standardness of their lengths.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPathFit (w a b : M) : Prop :=
  belongs b w ∧ isSubset b a ∧ ∀ T, groundSequences T b b → embeds T a

def groundPathFitF (w a b : Fin n) : Code n :=
  belongsF b w ⊓ (isSubsetF b a ⊓ allQ (impQ (groundSequencesF (Fin.last n) b.castSucc b.castSucc)
    (embedsF (Fin.last n) a.castSucc)))

theorem realize_groundPathFit (w a b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPathFitF w a b).Realize env vec ↔ groundPathFit (vec w) (vec a) (vec b) := by
  simp only [groundPathFitF, groundPathFit, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_isSubset,
    realize_groundSequences, realize_embeds, Fin.snoc_last, Fin.snoc_castSucc]

def groundPathBound (w a m : M) : Prop :=
  ∀ b, groundPathFit w a b → isSubset b m

def groundPathBoundF (w a m : Fin n) : Code n :=
  allQ (impQ (groundPathFitF w.castSucc a.castSucc (Fin.last n)) (isSubsetF (Fin.last n)
    m.castSucc))

theorem realize_groundPathBound (w a m : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPathBoundF w a m).Realize env vec ↔ groundPathBound (vec w) (vec a) (vec m) := by
  simp only [groundPathBoundF, groundPathBound, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_groundPathFit, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundPathRoot (w a b : M) : Prop :=
  groundPathFit w a b ∧ groundPathBound w a b

def groundPathRootF (w a b : Fin n) : Code n :=
  groundPathFitF w a b ⊓ groundPathBoundF w a b

theorem realize_groundPathRoot (w a b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPathRootF w a b).Realize env vec ↔ groundPathRoot (vec w) (vec a) (vec b) := by
  simp only [groundPathRootF, groundPathRoot, BoundedFormula.realize_inf, realize_groundPathFit,
    realize_groundPathBound]

variable [M ⊨ ZFC.theory] {w a b i m f A B D W X T : M}

theorem groundFunctions.finite (hw : omegaSet w) (hb : groundFinite B w)
    (hi : belongs i w) (hX : groundFunctions X i B) : groundFinite X w := by
  let φ : Code 3 := allQ (impQ (groundFunctionsF 3 2 0) (groundFiniteF 3 1))
  have h := ground_omega_induction hw φ ![B,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundFunctions,realize_groundFinite] at h
  apply h _ _ i hi X hX
  · intro j hj Y hY
    apply groundFinite.singleton (x := j) hw
    intro f
    constructor
    · intro hf
      apply isEmptySet.unique _ hj
      intro p hp
      obtain ⟨x,hx,_,_,_⟩ := ((hY f).mp hf).1 p hp
      exact hj x hx
    · intro he
      subst f
      exact (hY j).mpr ⟨fun p hp => (hj p hp).elim,fun x hx => (hj x hx).elim⟩
  · intro i _ ih j hs Y hY
    obtain ⟨S,hS,_⟩ := ground_functions i B
    obtain ⟨V,hV,_⟩ := ground_product S B
    obtain ⟨m,hm,he⟩ := (ih S hS).product hw hb hV
    exact ⟨m,hm,(groundFunctions.successor_embeds hs hY hS hV).trans he⟩

theorem ground_bounded_sequences (hw : omegaSet w) (hi : belongs i w) (B : M) :
    ∃! T, groundSequences T B i := by
  obtain ⟨V,hv,_⟩ := ground_sequences B hw
  obtain ⟨T,ht⟩ := ground_separate V (groundFiniteSequenceF 2 0 1) ![B,i]
  have hT : groundSequences T B i := by
    intro t
    simp only [ht,realize_groundFiniteSequence]
    refine ⟨And.right,fun h => ⟨(hv _).mpr ?_,h⟩⟩
    obtain ⟨k,hk,hk'⟩ := h
    exact ⟨k,hw.transitive _ hi _ hk,hk'⟩
  exact ⟨T,hT,fun _ h => extensionality fun t => (h t).trans (hT t).symm⟩

theorem groundSequences.finite (hw : omegaSet w) (hb : groundFinite B w)
    (hi : belongs i w) (ht : groundSequences T B i) : groundFinite T w := by
  let φ : Code 3 := allQ (impQ (groundSequencesF 3 0 2) (groundFiniteF 3 1))
  have ind := ground_omega_induction hw φ ![B,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundSequences,realize_groundFinite] at ind
  apply ind _ _ i hi T ht
  · intro j hj Y hY
    apply groundFinite.empty hw
    intro y hy
    obtain ⟨k,hk,_⟩ := (hY _).mp hy
    exact hj _ hk
  · intro j hj ih k hs Y hY
    obtain ⟨S,hS,_⟩ := ground_bounded_sequences hw hj B
    obtain ⟨V,hV,_⟩ := ground_functions j B
    apply groundFinite.union hw (ih S hS) (hV.finite hw hb hj)
    intro y hy
    obtain ⟨l,hl,hf⟩ := (hY _).mp hy
    rcases (hs _).mp hl with hl | rfl
    · exact .inl ((hS _).mpr ⟨l,hl,hf⟩)
    · exact .inr ((hV _).mpr hf)

theorem groundPathFit.one (hw : omegaSet w) (ha : belongs a w) (hne : ¬ isEmptySet a) :
    ∃ b, groundPathFit w a b ∧ ¬ isEmptySet b := by
  obtain ⟨e,he,he'⟩ := hw.1.1
  obtain ⟨b,hb,hs⟩ := hw.1.2 e he
  have heq (y : M) (hy : belongs y b) : y = e :=
    ((hs _).mp hy).resolve_left (he' _)
  have hea : belongs e a := by
    rcases ground_ordinal_compare (hw.member_ordinal he) (hw.member_ordinal ha) with h | h | h
    · exact h
    · exact (hne (h ▸ he')).elim
    · exact (he' a h).elim
  refine ⟨b,⟨hb,fun y hy => (heq y hy).symm ▸ hea,?_⟩,fun he => he e ((hs _).mpr (.inr rfl))⟩
  intro T hT
  apply embeds.subset
  intro t ht
  obtain ⟨j,hj,hf⟩ := (hT _).mp ht
  obtain rfl := heq _ hj
  have ht' : isEmptySet t := by
    intro p hp
    obtain ⟨x,hx,_⟩ := hf.1 _ hp
    exact he' _ hx
  exact he'.unique ht' ▸ hea

theorem ground_path_root (hw : omegaSet w) (ha : belongs a w) (hne : ¬ isEmptySet a) :
    ∃ b, groundPathRoot w a b ∧ ¬ isEmptySet b := by
  obtain ⟨c,hc,hc'⟩ := groundPathFit.one hw ha hne
  obtain ⟨D,hD⟩ := ground_separate w (groundPathBoundF 0 1 2) ![w,a]
  simp only [realize_groundPathBound] at hD
  have had := (hD a).mpr ⟨ha,fun _ h => h.2.1⟩
  obtain ⟨b,hb,hmin⟩ := ground_minimal (show ∃ b, belongs b D from ⟨a,had⟩)
  obtain ⟨hb,hb'⟩ := (hD _).mp hb
  have hne' : ¬ isEmptySet b := fun he => hc' fun y hy => he y (hb' c hc y hy)
  obtain ⟨i,hi,hs⟩ := (hw.zero_or_successor hb).resolve_left hne'
  have hnot : ¬ groundPathBound w a i :=
    fun h => hmin i ((hs _).mpr (.inr rfl)) ((hD i).mpr ⟨hi,h⟩)
  unfold groundPathBound at hnot
  push Not at hnot
  obtain ⟨u,hu,hnu⟩ := hnot
  have hiu : belongs i u := by
    rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal hu.1) with h | h | h
    · exact h
    · exact (hnu (h ▸ (show isSubset i i from fun _ h => h))).elim
    · exact (hnu ((hw.member_ordinal hi).1 u h)).elim
  have heq : b = u := by
    apply extensionality
    intro y
    refine ⟨fun hy => ?_,hb' u hu y⟩
    rcases (hs _).mp hy with hy | rfl
    · exact (hw.member_ordinal hu.1).1 i hiu y hy
    · exact hiu
  exact ⟨b,⟨heq.symm ▸ hu,hb'⟩,hne'⟩

/-- Slow the growth of a width to allow a list for every short path. -/
theorem groundWidth.paths (hw : omegaSet w) (hf : groundWidth w f) :
    ∃ g, groundWidth w g ∧ ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ T, groundSequences T b b → embeds T a := by
  obtain ⟨g,hg,he⟩ := ground_uniformize w
    (exQ (graphAtF 0 2 4 ⊓ (groundPathRootF 1 4 3 ⊓ notQ (isEmptySetF 3)))) ![f,w] (by
      intro i hi
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundPathRoot,notQ,BoundedFormula.realize_not,realize_isEmptySet]
      obtain ⟨a,ha,hfa,_⟩ := hf.1.2 i hi
      obtain ⟨b,hb,hb'⟩ := ground_path_root hw ha (hf.2.1 _ _ hfa)
      exact ⟨b,a,hfa,hb,hb'⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundPathRoot,notQ,BoundedFormula.realize_not,realize_isEmptySet] at he
  refine ⟨g,⟨hg.bounded_by ?_,?_,?_⟩,?_⟩
  · intro i b hb
    obtain ⟨_,_,hr,_⟩ := he i b hb
    exact hr.1.1
  · intro i b hb
    obtain ⟨_,_,_,hr⟩ := he i b hb
    exact hr
  · intro c hc
    obtain ⟨W,hW,hu⟩ := ground_bounded_sequences hw hc c
    have hfin := groundFinite.omega_member hc
    obtain ⟨k,hk,hkw⟩ := hW.finite hw hfin hc
    obtain ⟨l,hl,hcl,hkl⟩ := hw.bound_step hc hk
    obtain ⟨N,hN,hn⟩ := hf.2.2 l hl
    refine ⟨N,hN,?_⟩
    intro i b hb hi
    obtain ⟨a,hfa,hr,_⟩ := he i b hb
    have hla := hn i a hfa hi
    apply hr.2 c
    refine ⟨hc,fun z hz => hla _ (hcl z hz),?_⟩
    intro V hv
    obtain rfl := hu V hv
    exact hkw.weaken (fun z hz => hla _ ((hw.member_ordinal hl).1 _ hkl z hz))
  · intro i a b hfa hb
    obtain ⟨a',hfa',hr,_⟩ := he i b hb
    obtain rfl := hf.1.single (hg.domain hb) hfa hfa'
    exact hr.1.2.2

end Michael.Internal
