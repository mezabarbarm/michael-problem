module

public import Michael.Forcing.GroundRegularLetters

/-!
# Total internal decoding of letters

The decoder returns the distinguished coordinate t for blanks and
invalid letters. Its graph is defined by a fixed formula and is unique.
The encoding is a right inverse on every supplied set of admissible
coordinates. No enumeration of all external tuples is involved.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R C X E J K i f w Y U t d e : M}

def groundRegularRead (U K i t w f : M) : Prop :=
  (belongs f U ∧ groundRegularCode K i f w) ∨
    (f = t ∧ ¬ ∃ g, belongs g U ∧ groundRegularCode K i g w)

def groundRegularReadF (U K i t w f : Fin n) : Code n :=
  (belongsF f U ⊓ groundRegularCodeF K i f w) ⊔
    (sameF f t ⊓ notQ (exQ (belongsF (Fin.last n) U.castSucc ⊓
      groundRegularCodeF K.castSucc i.castSucc (Fin.last n) w.castSucc)))

theorem realize_groundRegularRead (U K i t w f : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularReadF U K i t w f).Realize a v ↔
      groundRegularRead (v U) (v K) (v i) (v t) (v w) (v f) := by
  simp only [groundRegularReadF, groundRegularRead, exQ, notQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_same, realize_belongs, realize_groundRegularCode, Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularReader (U K i t Y d : M) : Prop :=
  surjectiveGraph d Y U ∧ ∀ w, belongs w Y → ∀ f, graphAt d w f ↔ groundRegularRead U K i t w f

def groundRegularReaderF (U K i t Y d : Fin n) : Code n :=
  surjectiveGraphF d Y U ⊓ allQ (impQ (belongsF (Fin.last n) Y.castSucc) (allQ (iffQ
    (graphAtF d.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundRegularReadF U.castSucc.castSucc K.castSucc.castSucc i.castSucc.castSucc
      t.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundRegularReader (U K i t Y d : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularReaderF U K i t Y d).Realize a v ↔
      groundRegularReader (v U) (v K) (v i) (v t) (v Y) (v d) := by
  simp only [groundRegularReaderF, groundRegularReader, allQ, impQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_surjectiveGraph, realize_graphAt, realize_belongs,
    realize_groundRegularRead, Fin.snoc_last, Fin.snoc_castSucc]

theorem groundRegularReader.read_blank (h : groundRegularReader U K i t Y d)
    (hw : belongs w Y) (he : isEmptySet w) : graphAt d w t :=
  (h.2 w hw t).mpr (.inr ⟨rfl,fun ⟨_,_,hc⟩ => hc.ne_blank he⟩)

theorem groundRegularReader.read_code (h : groundRegularReader U K i t Y d)
    (hw : belongs w Y) (hf : belongs f U) (hc : groundRegularCode K i f w) : graphAt d w f :=
  (h.2 w hw f).mpr (.inl ⟨hf,hc⟩)

theorem groundRegularReader.read_invalid (h : groundRegularReader U K i t Y d)
    (hw : belongs w Y) (he : ¬ ∃ f, belongs f U ∧ groundRegularCode K i f w) : graphAt d w t :=
  (h.2 w hw t).mpr (.inr ⟨rfl,he⟩)

variable [M ⊨ ZFC.theory]

theorem groundRegularReader.unique (h : groundRegularReader U K i t Y d) {d' : M}
    (h' : groundRegularReader U K i t Y d') : d = d' :=
  (show functionOn d Y from ⟨U,h.1.1⟩).ext ⟨U,h'.1.1⟩ fun w hw f =>
    (h.2 w hw f).trans (h'.2 w hw f).symm

/-- Build the inverse on the image and give every other input the value t. -/
theorem ground_regular_reader (ht : belongs t U) (he : injectiveGraph e U Y)
    (hc : ∀ f, belongs f U → ∀ w, graphAt e f w ↔ groundRegularCode K i f w) :
    ∃! d, groundRegularReader U K i t Y d := by
  have hstep (w : M) (_ : belongs w Y) : ∃! f, groundRegularRead U K i t w f := by
    by_cases h : ∃ f, belongs f U ∧ groundRegularCode K i f w
    · obtain ⟨f,hf,hfw⟩ := h
      refine ⟨f,.inl ⟨hf,hfw⟩,?_⟩
      rintro g (⟨hg,hgw⟩|⟨_,hne⟩)
      · exact he.2 g f w ⟨(hc g hg w).mpr hgw,(hc f hf w).mpr hfw⟩
      · exact (hne ⟨f,hf,hfw⟩).elim
    · refine ⟨t,.inr ⟨rfl,h⟩,?_⟩
      rintro g (hg|⟨hgt,_⟩)
      · exact (h ⟨g,hg⟩).elim
      · exact hgt
  obtain ⟨d,hd,hr⟩ := ground_definable_function Y U (groundRegularReadF 0 1 2 3 4 5)
    ![U,K,i,t] (groundRegularRead U K i t)
    (fun _ _ => realize_groundRegularRead _ _ _ _ _ _ _ _) hstep (by
      rintro _ _ f (⟨hf,_⟩|⟨rfl,_⟩)
      · exact hf
      · exact ht)
  have h : groundRegularReader U K i t Y d := by
    refine ⟨⟨hd,?_⟩,hr⟩
    intro f hf
    obtain ⟨w,hw,hfw,_⟩ := he.1.2 f hf
    exact ⟨w,hw,(hr w hw f).mpr (.inl ⟨hf,(hc f hf w).mp hfw⟩)⟩
  exact ⟨d,h,fun _ h' => h'.unique h⟩

theorem groundRegularCarrier.reader (hC : groundRegularCarrier P R C)
    (hp : isSubset P X) (he : powerSet E X) (hy : groundLetters Y K E)
    (hi : injectiveGraph i J K) (hu : ∀ f, belongs f U → functionGraph f J C)
    (ht : belongs t U) : ∃! d, groundRegularReader U K i t Y d := by
  obtain ⟨_,hg,hc⟩ := hC.encodeGraph hp he hy hi hu
  exact ground_regular_reader ht hg hc

/-- The hypothesis on U concerns only the admissible graphs supplied by
the stage. Neither the entire product nor a choice of inverse outside
the universe of the model is needed. -/
theorem groundAlphabet.regularReader {κ α L ω : M} (hl : groundAlphabet κ K L)
    (hκ : ordinalSet κ) (ha : belongs α κ) (hh : groundHistories P α L ω)
    (hC : groundRegularCarrier P R C) (hi : injectiveGraph i J K)
    (hu : ∀ f, belongs f U → functionGraph f J C) (ht : belongs t U) :
    ∃ Y e d, graphAt L α Y ∧ injectiveGraph e U Y ∧ groundRegularReader U K i t Y d ∧
      (∀ w, isEmptySet w → belongs w Y ∧ graphAt d w t) ∧
      ∀ f, belongs f U → ∀ w, graphAt e f w →
        groundRegularCode K i f w ∧ graphAt d w f := by
  obtain ⟨Y,hY,X,E,hx,he,hy⟩ := hl.coordinate hκ ha
  obtain ⟨e,hg,hc⟩ := hC.encodeGraph (hh.subset hx) he hy hi hu
  obtain ⟨d,hd,_⟩ := ground_regular_reader ht hg hc
  refine ⟨Y,e,d,hY,hg,hd,?_,?_⟩
  · intro w hw
    have hw' := (hy w).mpr (.inl hw)
    exact ⟨hw',hd.read_blank hw' hw⟩
  · intro f hf w hfw
    have h := (hc f hf w).mp hfw
    exact ⟨h,hd.read_code (hg.1.value hf hfw) hf h⟩

end Michael.Internal
