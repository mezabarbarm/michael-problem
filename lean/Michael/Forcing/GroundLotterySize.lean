module

public import Michael.Forcing.GroundIndexSize

/-!
# The size of a bounded lottery's index set inside the ground model

The representation of an optional index uses the empty set and
singletons. The children of the lottery use the optional dependent
sum of the child index sets of its components. Every set, family and
injection in the construction is internal.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {A B I F K O S T : M}

def groundOption (O A : M) : Prop :=
  ∀ p, belongs p O ↔ isEmptySet p ∨ ∃ x, belongs x A ∧ singletonSet p x

def groundOptionF (O A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) O.castSucc)
    (isEmptySetF (Fin.last n) ⊔ exQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc ⊓
      singletonSetF (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundOption (O A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundOptionF O A).Realize a v ↔ groundOption (v O) (v A) := by
  simp only [groundOptionF,groundOption,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_belongs,realize_isEmptySet,realize_singletonSet,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundFiberPairs (B i A : M) : Prop :=
  ∀ p, belongs p B ↔ ∃ x, belongs x A ∧ pairCode p i x

def groundFiberPairsF (B i A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) B.castSucc)
    (exQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc ⊓
      pairCodeF (Fin.last n).castSucc i.castSucc.castSucc (Fin.last (n+1)))))

theorem realize_groundFiberPairs (B i A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFiberPairsF B i A).Realize a v ↔ groundFiberPairs (v B) (v i) (v A) := by
  simp only [groundFiberPairsF,groundFiberPairs,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

def groundSigma (S I F : M) : Prop :=
  ∀ p, belongs p S ↔ ∃ i, belongs i I ∧ ∃ A x,
    graphAt F i A ∧ belongs x A ∧ pairCode p i x

def groundSigmaF (S I F : Fin n) : Code n :=
  let p := (Fin.last n).castSucc.castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc.castSucc
  let A := (Fin.last (n+2)).castSucc
  let x := Fin.last (n+3)
  allQ (iffQ (belongsF (Fin.last n) S.castSucc)
    (exQ (belongsF (Fin.last (n+1)) I.castSucc.castSucc ⊓
      exQ (exQ (graphAtF F.castSucc.castSucc.castSucc.castSucc i A ⊓
        (belongsF x A ⊓ pairCodeF p i x))))))

theorem realize_groundSigma (S I F : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSigmaF S I F).Realize a v ↔ groundSigma (v S) (v I) (v F) := by
  simp only [groundSigmaF,groundSigma,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

private theorem singleton_image (A : M) :
    ∃ B, embeds B A ∧ ∀ p, belongs p B ↔ ∃ x, belongs x A ∧ singletonSet p x := by
  obtain ⟨B,f,hf,he⟩ := ground_function A (singletonSetF 1 0) (default : Fin 0 → M) (by
    intro x _
    simp only [realize_singletonSet]
    change ∃! p, singletonSet p x
    obtain ⟨p,hp⟩ := doubleton_exists x x
    have h := singleton_iff.mpr hp
    exact ⟨p,h,fun _ h' => extensionality fun z => (h' z).trans (h z).symm⟩)
  simp only [realize_singletonSet] at he
  refine ⟨B,hf.reverse,fun p => ⟨fun hp => ?_,?_⟩⟩
  · obtain ⟨x,hx,hxp⟩ := hf.2 _ hp
    exact ⟨x,hx,(he x hx p).mp hxp⟩
  · rintro ⟨x,hx,hp⟩
    exact hf.1.value hx ((he x hx p).mpr hp)

theorem ground_option (A : M) : ∃! O, groundOption O A := by
  obtain ⟨B,_,hB⟩ := singleton_image A
  obtain ⟨w,hw⟩ := ground_omega M
  obtain ⟨e,_,he⟩ := hw.1.1
  obtain ⟨E,hE⟩ := doubleton_exists e e
  obtain ⟨O,hO⟩ := ground_union₂ E B
  have ho : groundOption O A := by
    intro p
    have hp : belongs p E ↔ isEmptySet p :=
      (singleton_iff.mpr hE p).trans ⟨fun eq => eq.symm ▸ he,fun h => h.unique he⟩
    exact (hO p).trans (or_congr hp (hB p))
  exact ⟨O,ho,fun _ hu => extensionality fun p => (hu p).trans (ho p).symm⟩

theorem groundIndexSize.option (hK : groundIndexSize K) (ha : embeds A K)
    (ho : groundOption O A) : embeds O K := by
  obtain ⟨B,hb,hB⟩ := singleton_image A
  obtain ⟨w,hw⟩ := ground_omega M
  obtain ⟨e,_,he⟩ := hw.1.1
  refine hK.adjoin (x := e) (hb.trans ha) (fun p hp => ?_)
  rcases (ho p).mp hp with h | h
  · exact .inr (h.unique he)
  · exact .inl ((hB p).mpr h)

private theorem fiber_image (i A : M) : ∃ B, groundFiberPairs B i A ∧ embeds B A := by
  obtain ⟨B,f,hf,he⟩ := ground_function A (pairCodeF 2 0 1) ![i] (by
    intro x _
    simp only [realize_pairCode]
    change ∃! p, pairCode p i x
    obtain ⟨p,hp⟩ := pairCode_exists i x
    exact ⟨p,hp,fun _ h' => h'.unique hp⟩)
  simp only [realize_pairCode] at he
  refine ⟨B,fun p => ⟨fun hp => ?_,?_⟩,hf.reverse⟩
  · obtain ⟨x,hx,hxp⟩ := hf.2 _ hp
    exact ⟨x,hx,(he x hx p).mp hxp⟩
  · rintro ⟨x,hx,hp⟩
    exact hf.1.value hx ((he x hx p).mpr hp)

private theorem fiber_family (hF : functionOn F I) :
    ∃ Y G, surjectiveGraph G I Y ∧ ∀ i, belongs i I → ∀ B,
      graphAt G i B ↔ ∃ A, graphAt F i A ∧ groundFiberPairs B i A := by
  let φ : Code 3 := exQ (graphAtF 0 1 3 ⊓ groundFiberPairsF 2 1 3)
  have hφ (i B : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F] i) B) ↔
      ∃ A, graphAt F i A ∧ groundFiberPairs B i A := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundFiberPairs]
    rfl
  obtain ⟨_,hF⟩ := hF
  obtain ⟨Y,G,hG,he⟩ := ground_function I φ ![F] (by
    intro i hi
    simp only [hφ]
    obtain ⟨A,_,hA,hu⟩ := hF.2 i hi
    obtain ⟨B,hB,_⟩ := fiber_image i A
    refine ⟨B,⟨A,hA,hB⟩,?_⟩
    rintro B' ⟨A',hA',hB'⟩
    obtain rfl := hu A' hA'
    exact extensionality fun p => (hB' p).trans (hB p).symm)
  exact ⟨Y,G,hG,fun i hi B => (he i hi B).trans (hφ i B)⟩

theorem ground_sigma (hF : functionOn F I) : ∃! S, groundSigma S I F := by
  obtain ⟨Y,G,hG,he⟩ := fiber_family hF
  obtain ⟨S,hS⟩ := ground_union Y
  have hs : groundSigma S I F := by
    intro p
    rw [hS p]
    constructor
    · rintro ⟨B,hB,hp⟩
      obtain ⟨i,hi,hb⟩ := hG.2 _ hB
      obtain ⟨A,hA,hb⟩ := (he i hi B).mp hb
      obtain ⟨x,hx,hpx⟩ := (hb p).mp hp
      exact ⟨i,hi,A,x,hA,hx,hpx⟩
    · rintro ⟨i,hi,A,x,hA,hx,hpx⟩
      obtain ⟨B,hB,_⟩ := fiber_image i A
      exact ⟨B,hG.1.value hi ((he i hi B).mpr ⟨A,hA,hB⟩),(hB p).mpr ⟨x,hx,hpx⟩⟩
  exact ⟨S,hs,fun _ hu => extensionality fun p => (hu p).trans (hs p).symm⟩

theorem groundIndexSize.sigma (hK : groundIndexSize K) (hi : embeds I K)
    (hF : functionOn F I) (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A K)
    (hs : groundSigma S I F) : embeds S K := by
  obtain ⟨Y,G,hG,he⟩ := fiber_family hF
  refine hK.union hi (show functionOn G I from ⟨Y,hG.1⟩) ?_ ?_
  · intro i hi B hB
    obtain ⟨A,hA,hb⟩ := (he i hi B).mp hB
    obtain ⟨B',hb',ha⟩ := fiber_image i A
    have eq : B = B' := extensionality fun p => (hb p).trans (hb' p).symm
    exact eq.symm ▸ ha.trans (hc i hi A hA)
  · intro p hp
    obtain ⟨i,hi,A,x,hA,hx,hpx⟩ := (hs p).mp hp
    obtain ⟨B,hB,_⟩ := fiber_image i A
    exact ⟨i,hi,B,(he i hi B).mpr ⟨A,hA,hB⟩,(hB p).mpr ⟨x,hx,hpx⟩⟩

/-- Internal counterpart of the child index estimate in NamedLottery.size.
Only the individual component estimates are required. -/
theorem groundIndexSize.lottery (hK : groundIndexSize K) (hi : embeds I K)
    (hF : functionOn F I) (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A K) :
    ∃ S T e, groundSigma S I F ∧ groundOption T S ∧ injectiveGraph e T K := by
  obtain ⟨S,hs,_⟩ := ground_sigma hF
  obtain ⟨T,ht,_⟩ := ground_option S
  obtain ⟨e,he⟩ := hK.option (hK.sigma hi hF hc hs) ht
  exact ⟨S,T,e,hs,ht,he⟩

end Michael.Internal
