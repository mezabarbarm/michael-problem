module

public import Michael.Forcing.GroundRegularGraphs
public import Michael.Forcing.GroundHistories

/-!
# Coding internal Boolean coordinates by letters of the fixed alphabet

A coordinate f is an internal graph from J to the regular algebra C of a
history order P. Given an internal injection i from J to K, extend f along
i using the empty set at the unused indices. Because P is a subset of the
raw prefixes X, every value is a member of the internal power set of X.
The singleton of the extended graph is the letter. The empty letter
remains available even when the extended graph has empty domain.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R C X E J K i f g w k j A Y U t d : M}

def groundRegularEntry (i f k A : M) : Prop :=
  (∃ j, graphAt i j k ∧ graphAt f j A) ∨
    ((¬ ∃ j, graphAt i j k) ∧ isEmptySet A)

def groundRegularEntryF (i f k A : Fin n) : Code n :=
  exQ (graphAtF i.castSucc (Fin.last n) k.castSucc ⊓
    graphAtF f.castSucc (Fin.last n) A.castSucc) ⊔
  (notQ (exQ (graphAtF i.castSucc (Fin.last n) k.castSucc)) ⊓ isEmptySetF A)

theorem realize_groundRegularEntry (i f k A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularEntryF i f k A).Realize a v ↔
      groundRegularEntry (v i) (v f) (v k) (v A) := by
  simp only [groundRegularEntryF, groundRegularEntry, exQ, notQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, realize_graphAt, realize_isEmptySet,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularCode (K i f w : M) : Prop :=
  ∃ g, singletonSet w g ∧ functionOn g K ∧
    ∀ k, belongs k K → ∀ A, graphAt g k A ↔ groundRegularEntry i f k A

def groundRegularCodeF (K i f w : Fin n) : Code n :=
  exQ (singletonSetF w.castSucc (Fin.last n) ⊓ (functionOnF (Fin.last n) K.castSucc ⊓
    allQ (impQ (belongsF (Fin.last (n+1)) K.castSucc.castSucc) (allQ (iffQ
      (graphAtF (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))
      (groundRegularEntryF i.castSucc.castSucc.castSucc f.castSucc.castSucc.castSucc
        (Fin.last (n+1)).castSucc (Fin.last (n+2))))))))

theorem realize_groundRegularCode (K i f w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularCodeF K i f w).Realize a v ↔ groundRegularCode (v K) (v i) (v f) (v w) := by
  simp only [groundRegularCodeF, groundRegularCode, exQ, allQ, impQ, iffQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_graphAt, realize_belongs,
    realize_singletonSet, realize_functionOn, realize_groundRegularEntry,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem groundRegularEntry.at_index (hi : injectiveGraph i J K) (hjk : graphAt i j k) :
    groundRegularEntry i f k A ↔ graphAt f j A := by
  constructor
  · rintro (⟨l,hlk,hl⟩|⟨hne,_⟩)
    · exact hi.2 l j k ⟨hlk,hjk⟩ ▸ hl
    · exact (hne ⟨j,hjk⟩).elim
  · exact fun h => .inl ⟨j,hjk,h⟩

theorem groundRegularCode.ne_blank (h : groundRegularCode K i f w) : ¬ isEmptySet w := by
  obtain ⟨g,hg,_⟩ := h
  exact fun he => he g ((hg g).mpr rfl)

/-- Reading a used index of a coded graph recovers its original subset. -/
theorem groundRegularCode.at_index [M ⊨ ZFC.theory] (h : groundRegularCode K i f w)
    (hi : injectiveGraph i J K) (hjk : graphAt i j k)
    (hg : belongs g w) (A : M) : graphAt g k A ↔ graphAt f j A := by
  obtain ⟨u,hu,_,he⟩ := h
  have hj := (show functionOn i J from ⟨K,hi.1⟩).domain hjk
  obtain rfl := (hu g).mp hg
  exact (he k (hi.1.value hj hjk) A).trans (groundRegularEntry.at_index hi hjk)

variable [M ⊨ ZFC.theory]

theorem groundRegularEntry.existsUnique (hi : injectiveGraph i J K)
    (hf : functionGraph f J C) (k : M) : ∃! A, groundRegularEntry i f k A := by
  by_cases h : ∃ j, graphAt i j k
  · obtain ⟨j,hjk⟩ := h
    have hj := (show functionOn i J from ⟨K,hi.1⟩).domain hjk
    simp only [groundRegularEntry.at_index hi hjk]
    exact (show functionOn f J from ⟨C,hf⟩).entry hj
  · obtain ⟨e,he⟩ := ground_separate K (.falsum : Code 1) (default : Fin 0 → M)
    have hempty : isEmptySet e := fun z hz => ((he z).mp hz).2
    refine ⟨e,.inr ⟨h,hempty⟩,?_⟩
    rintro A (⟨j,hj,_⟩|⟨_,ha⟩)
    · exact (h ⟨j,hj⟩).elim
    · exact extensionality fun p => iff_of_false (ha p) (hempty p)

theorem groundRegularCode.unique {w' : M} (h : groundRegularCode K i f w)
    (h' : groundRegularCode K i f w') : w = w' := by
  obtain ⟨g,hw,hg,he⟩ := h
  obtain ⟨g',hw',hg',he'⟩ := h'
  have hu := hg.ext hg' fun k hk A => (he k hk A).trans (he' k hk A).symm
  subst g'
  exact extensionality fun x => (hw x).trans (hw' x).symm

theorem groundRegularCode.injective {f' : M} (h : groundRegularCode K i f w)
    (h' : groundRegularCode K i f' w) (hi : injectiveGraph i J K)
    (hf : functionOn f J) (hf' : functionOn f' J) : f = f' := by
  obtain ⟨g,hg⟩ : ∃ g, belongs g w := by
    obtain ⟨g,hw,_⟩ := h
    exact ⟨g,(hw g).mpr rfl⟩
  apply hf.ext hf'
  intro j hj A
  obtain ⟨k,_,hjk,_⟩ := hi.1.2 j hj
  exact (h.at_index hi hjk hg A).symm.trans (h'.at_index hi hjk hg A)

theorem groundRegularCarrier.code (hC : groundRegularCarrier P R C)
    (hp : isSubset P X) (he : powerSet E X) (hy : groundLetters Y K E)
    (hi : injectiveGraph i J K) (hf : functionGraph f J C) :
    ∃ w, groundRegularCode K i f w ∧ belongs w Y := by
  have hb (k : M) (_ : belongs k K) (A : M) (ha : groundRegularEntry i f k A) :
      belongs A E := by
    apply (he A).mpr
    rcases ha with ⟨j,hj,hA⟩|⟨_,ha⟩
    · have hj' := (show functionOn i J from ⟨K,hi.1⟩).domain hj
      have h := (hC A).mp (hf.value hj' hA)
      exact fun p hpa => hp p (h.1.1 p hpa)
    · exact fun p hpa => (ha p hpa).elim
  obtain ⟨g,hg,hentry⟩ := ground_definable_function K E
    (groundRegularEntryF 0 1 2 3) ![i,f] (groundRegularEntry i f)
    (fun _ _ => realize_groundRegularEntry _ _ _ _ _ _)
    (fun k _ => groundRegularEntry.existsUnique hi hf k) hb
  obtain ⟨w,hw⟩ := doubleton_exists g g
  have h := singleton_iff.mpr hw
  exact ⟨w,⟨g,h,⟨E,hg⟩,hentry⟩,(hy w).mpr (.inr ⟨g,h,hg⟩)⟩

/-- The encoding itself is an injection belonging to M. -/
theorem groundRegularCarrier.encodeGraph (hC : groundRegularCarrier P R C)
    (hp : isSubset P X) (he : powerSet E X) (hy : groundLetters Y K E)
    (hi : injectiveGraph i J K) (hu : ∀ f, belongs f U → functionGraph f J C) :
    ∃ e, injectiveGraph e U Y ∧
      ∀ f, belongs f U → ∀ w, graphAt e f w ↔ groundRegularCode K i f w := by
  have h (f : M) (hf : belongs f U) := hC.code hp he hy hi (hu f hf)
  obtain ⟨e,hg,hge⟩ := ground_definable_function U Y (groundRegularCodeF 0 1 2 3)
    ![K,i] (groundRegularCode K i) (fun _ _ => realize_groundRegularCode _ _ _ _ _ _)
    (fun f hf => by
      obtain ⟨w,hw,_⟩ := h f hf
      exact ⟨w,hw,fun _ hw' => hw'.unique hw⟩)
    (fun f hf w hw => by
      obtain ⟨w',hw',hy'⟩ := h f hf
      exact hw'.unique hw ▸ hy')
  have hd : functionOn e U := ⟨Y,hg⟩
  refine ⟨e,⟨hg,?_⟩,hge⟩
  rintro f f' w ⟨hfw,hfw'⟩
  have hf := hd.domain hfw
  have hf' := hd.domain hfw'
  exact ((hge f hf w).mp hfw).injective ((hge f' hf' w).mp hfw') hi
    ⟨C,hu f hf⟩ ⟨C,hu f' hf'⟩

end Michael.Internal
