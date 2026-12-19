module

public import Michael.Forcing.GroundRankCriterion

/-!
# Cardinal equalities in the membership language (Theorem 1.1)

All sets, functions, cardinal comparisons and eventual bounds are internal
to one arbitrary model. No external enumeration of its reals is used.
The ambient type theory serves only as a metatheory.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.Article

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

/-- No real in B eventually bounds A. -/
def Unbounded (A B w : M) : Prop :=
  ¬ ∃ g, belongs g B ∧ ∀ f, belongs f A → groundEventuallyLE f g w

/-- Each real in B is eventually bounded by an element of A. -/
def Dominating (A B w : M) : Prop :=
  ∀ f, belongs f B → ∃ g, belongs g A ∧ groundEventuallyLE f g w

def UnboundedF (A B w : Fin n) : Code n :=
  notQ (exQ (belongsF (Fin.last n) B.castSucc ⊓ allQ
    (impQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc)
      (groundEventuallyLEF (Fin.last (n+1)) (Fin.last n).castSucc w.castSucc.castSucc))))

def DominatingF (A B w : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) B.castSucc) (exQ
    (belongsF (Fin.last (n+1)) A.castSucc.castSucc ⊓
      groundEventuallyLEF (Fin.last n).castSucc (Fin.last (n+1)) w.castSucc.castSucc)))

theorem realize_unbounded (A B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (UnboundedF A B w).Realize e v ↔ Unbounded (v A) (v B) (v w) := by
  simp only [UnboundedF, Unbounded, notQ, exQ, allQ, impQ,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs,
    realize_groundEventuallyLE, Fin.snoc_last, Fin.snoc_castSucc]

theorem realize_dominating (A B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (DominatingF A B w).Realize e v ↔ Dominating (v A) (v B) (v w) := by
  simp only [DominatingF, Dominating, exQ, allQ, impQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_groundEventuallyLE,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- b = d = c = aleph two. B itself witnesses both upper bounds.
The last two clauses quantify over every internal subfamily A of B. -/
def CardinalEqualities (M : Type u) [language.Structure M] : Prop :=
  ∃ w B K κ : M, omegaSet w ∧ baireSpace B w ∧ groundHartogs w K ∧ groundHartogs K κ ∧
    embeds B κ ∧ embeds κ B ∧ Unbounded B B w ∧ Dominating B B w ∧
    (∀ A, isSubset A B → Unbounded A B w → embeds κ A) ∧
    (∀ A, isSubset A B → Dominating A B w → embeds κ A)

def CardinalEqualitiesF : language.Sentence :=
  exQ (exQ (exQ (exQ (omegaSetF 0 ⊓ (baireSpaceF 1 0 ⊓
    (groundHartogsF 0 2 ⊓ (groundHartogsF 2 3 ⊓
    (embedsF 1 3 ⊓ (embedsF 3 1 ⊓ (UnboundedF 1 1 0 ⊓ (DominatingF 1 1 0 ⊓
    (allQ (impQ (isSubsetF 4 1) (impQ (UnboundedF 4 1 0) (embedsF 3 4))) ⊓
     allQ (impQ (isSubsetF 4 1) (impQ (DominatingF 4 1 0) (embedsF 3 4)))))))))))))))

theorem realize_cardinalEqualities (M : Type u) [language.Structure M] :
    (M ⊨ CardinalEqualitiesF) ↔ CardinalEqualities M := by
  change BoundedFormula.Realize CardinalEqualitiesF (default : Empty → M)
    (default : Fin 0 → M) ↔ _
  simp only [CardinalEqualitiesF, CardinalEqualities, allQ, exQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_omegaSet, realize_baireSpace, realize_groundHartogs,
    realize_embeds, realize_isSubset, realize_unbounded, realize_dominating]
  rfl

variable [M ⊨ ZFC.theory] {w B K κ A : M}

/-- Choose a larger natural at every coordinate by internal uniformization.
This works also when the ground model has nonstandard naturals. -/
theorem baire_unbounded (hw : omegaSet w) (hB : baireSpace B w) :
    Unbounded B B w := by
  rintro ⟨g, hg, hb⟩
  have hg' := (hB g).mp hg
  let φ : Code 4 := belongsF 3 0 ⊓ allQ (impQ (graphAtF 1 2 4) (belongsF 4 3))
  have hφ (i j : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,g] i) j) ↔
      belongs j w ∧ ∀ m, graphAt g i m → belongs m j := by
    simp only [φ, allQ, impQ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_belongs, realize_graphAt]
    rfl
  obtain ⟨f, ⟨Y, hy⟩, hf⟩ := ground_uniformize w φ ![w,g] (by
    intro i hi
    obtain ⟨m, hm, _, hu⟩ := hg'.2 i hi
    obtain ⟨j, hj, hs⟩ := hw.1.2 m hm
    refine ⟨j, (hφ i j).mpr ⟨hj, ?_⟩⟩
    intro m' hm'
    obtain rfl := hu m' hm'
    exact (hs _).mpr (.inr rfl))
  simp only [hφ] at hf
  have hfw : functionGraph f w w := hy.restrict_range fun i j hij => (hf i j hij).1
  obtain ⟨N, hN, hle⟩ := hb f ((hB f).mpr hfw)
  obtain ⟨m, _, hgm, _⟩ := hg'.2 N hN
  obtain ⟨j, _, hfj, _⟩ := hfw.2 N hN
  exact ground_not_self m (hle N hN (ground_not_self N) j m hfj hgm m ((hf N j hfj).2 m hgm))

theorem dominating_unbounded (hw : omegaSet w) (hB : baireSpace B w)
    (ha : isSubset A B) (hd : Dominating A B w) : Unbounded A B w := by
  rintro ⟨g, hg, hb⟩
  apply baire_unbounded hw hB
  refine ⟨g, hg, ?_⟩
  intro f hf
  obtain ⟨a, hA, hfa⟩ := hd f hf
  exact groundEventuallyLE.trans hw ((hB a).mp (ha a hA)) hfa (hb a hA)

theorem equalities_of_small_bounded (hw : omegaSet w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hκ : groundHartogs K κ)
    (hsize : embeds B κ) (hb : groundSmallBounded B w K) :
    CardinalEqualities M := by
  have lower (A : M) (ha : isSubset A B) (hu : Unbounded A B w) : embeds κ A :=
    (hκ.dichotomy A).resolve_left fun he => hu (hb A ha he)
  have hu := baire_unbounded hw hB
  refine ⟨w, B, K, κ, hw, hB, hK, hκ, hsize, lower B (fun _ h => h) hu, hu, ?_, lower, ?_⟩
  · exact fun f hf => ⟨f, hf, groundEventuallyLE.refl hw ((hB f).mp hf)⟩
  · exact fun A ha hd => lower A ha (dominating_unbounded hw hB ha hd)

theorem equalities_of_rank_principle (h : groundRankPrinciple M) : CardinalEqualities M := by
  obtain ⟨w, B, K, κ, hw, hB, hK, hκ, hsize, hb, _⟩ := h
  exact equalities_of_small_bounded hw hB hK hκ hsize hb

/-- Lemma 1.3. The upper bound on c and the lower bound on b suffice. -/
theorem lemma_1_3 (hw : omegaSet w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hκ : groundHartogs K κ)
    (hsize : embeds B κ) (hlower : ∀ A, isSubset A B → Unbounded A B w → embeds κ A)
    (hm : ¬ noMichael M) : ∃ R, groundRankData R B w κ := by
  by_contra hn
  apply hm
  refine ground_no_michael_of_no_rank hw hK hκ hB hsize ?_ (fun R h => hn ⟨R,h⟩)
  intro A ha hsmall
  by_contra hu
  exact hκ.large ((hlower A ha hu).trans hsmall)

end Michael.Internal.Article
