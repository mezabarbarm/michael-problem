module

public import Michael.Forcing.GroundRelativeLaverComposition
public import Michael.Forcing.GroundProperChain

/-!
# Diagonal slaloms inside the ground model

For an internal width f, let g be an internal positive width with g² ≤ f.
Given an internal sequence (A_k) of g-slaloms, take the union of A_k(i)
for k < g(i). This includes A_0 everywhere and every A_k eventually.
All numbers and thresholds here belong to the model's ω, not Lean's ℕ.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w f g F i a b z U H A : M}

/-- Pointwise inclusion on the tail starting at N. -/
def groundSlalomTail (w N A H : M) : Prop :=
  ∀ i, belongs i w → ¬ belongs i N →
    ∀ X Y, graphAt A i X → graphAt H i Y → isSubset X Y

/-- The union at a fixed coordinate i, over k < b, and its size bound. -/
theorem groundSlalom.diagonal_row (hw : omegaSet w) (hF : functionOn F w)
    (hs : ∀ k S, graphAt F k S → groundSlalom w g S)
    (hi : belongs i w) (hb : belongs b w) (hg : graphAt g i b)
    (hsq : ∀ W, groundProduct W b b → embeds W a) :
    ∃ D, embeds D a ∧ ∀ y, belongs y D ↔
      ∃ k, belongs k b ∧ ∃ S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X := by
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ graphAtF 4 1 3)
  have hφ (k X : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,i] k) X) ↔
      ∃ S, graphAt F k S ∧ graphAt S i X := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    rfl
  obtain ⟨B,J,hJ,he⟩ := ground_function b φ ![F,i] (by
    intro k hk
    simp only [hφ]
    obtain ⟨S,hS,huniq⟩ := hF.entry (hw.transitive _ hb _ hk)
    obtain ⟨X,hX,hX'⟩ := (hs k S hS).1.entry hi
    refine ⟨X,⟨S,hS,hX⟩,?_⟩
    rintro Y ⟨T,hT,hY⟩
    obtain rfl := huniq T hT
    exact hX' Y hY)
  simp only [hφ] at he
  obtain ⟨D,hD⟩ := ground_union B
  refine ⟨D,?_,?_⟩
  · obtain ⟨W,hW,_⟩ := ground_product b b
    apply embeds.trans _ (hsq W hW)
    apply embeds_indexed_union_product hW (embeds.refl b) (show functionOn J b from ⟨B,hJ.1⟩)
    · intro k hk X hX
      obtain ⟨S,hS,h⟩ := (he k hk X).mp hX
      exact (hs k S hS).2 _ _ h _ hg
    · intro y hy
      obtain ⟨X,hX,hyX⟩ := (hD y).mp hy
      obtain ⟨k,hk,hkX⟩ := hJ.2 X hX
      exact ⟨k,hk,X,hkX,hyX⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨X,hX,hyX⟩ := (hD y).mp hy
      obtain ⟨k,hk,hkX⟩ := hJ.2 X hX
      obtain ⟨S,hS,h⟩ := (he k hk X).mp hkX
      exact ⟨k,hk,S,X,hS,h,hyX⟩
    · rintro ⟨k,hk,S,X,hS,h,hyX⟩
      exact (hD y).mpr ⟨X,hJ.1.value hk ((he k hk X).mpr ⟨S,hS,h⟩),hyX⟩

/-- The graph H is built by internal Collection and Choice. No ambient
enumeration or standardness of the natural numbers is required. -/
theorem groundSlalom.diagonal (hw : omegaSet w) (hf : groundWidth w f)
    (hg : groundWidth w g)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (hF : functionOn F w) (hs : ∀ k S, graphAt F k S → groundSlalom w g S) :
    ∃ H, groundSlalom w f H ∧ ∀ i D b, graphAt H i D → graphAt g i b →
      ∀ y, belongs y D ↔ ∃ k, belongs k b ∧
        ∃ S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X := by
  let φ : Code 5 := exQ (exQ (graphAtF 0 3 5 ⊓ (graphAtF 1 3 6 ⊓
    (embedsF 4 5 ⊓ allQ (iffQ (belongsF 7 4) (exQ (belongsF 8 6 ⊓
      exQ (exQ (graphAtF 2 8 9 ⊓ (graphAtF 9 3 10 ⊓ belongsF 7 10))))))))))
  have hφ (i D : M) : φ.Realize default (Fin.snoc (Fin.snoc ![f,g,F] i) D) ↔
      ∃ a b, graphAt f i a ∧ graphAt g i b ∧ embeds D a ∧ ∀ y, belongs y D ↔
        ∃ k, belongs k b ∧ ∃ S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X := by
    simp only [φ,exQ,allQ,iffQ,BoundedFormula.realize_iff,
      BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_embeds]
    rfl
  obtain ⟨H,hH,he⟩ := ground_uniformize w φ ![f,g,F] (by
    intro i hi
    simp only [hφ]
    obtain ⟨a,_,ha,_⟩ := hf.1.2 i hi
    obtain ⟨b,hb,hb',_⟩ := hg.1.2 i hi
    obtain ⟨D,hD,h⟩ := groundSlalom.diagonal_row hw hF hs hi hb hb' (hsq i a b ha hb')
    exact ⟨D,a,b,ha,hb',hD,h⟩)
  simp only [hφ] at he
  refine ⟨H,⟨hH,?_⟩,?_⟩
  · intro i D hD a ha
    obtain ⟨a',_,ha',_,he',_⟩ := he i D hD
    obtain rfl := hf.1.single (hH.domain hD) ha ha'
    exact he'
  · intro i D b hD hb
    obtain ⟨_,b',_,hb',_,he'⟩ := he i D hD
    obtain rfl := hg.1.single (hH.domain hD) hb hb'
    exact he'

/-- At zero the distinguished slalom is covered on all coordinates;
every other slalom of the internal countable family is covered eventually. -/
theorem groundSlalom.envelope (hw : omegaSet w) (hf : groundWidth w f)
    (hg : groundWidth w g)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (hu : embeds U w) (ha : belongs A U) (hs : ∀ S, belongs S U → groundSlalom w g S) :
    ∃ H, groundSlalom w f H ∧
      (∀ i X Y, graphAt A i X → graphAt H i Y → isSubset X Y) ∧
      ∀ S, belongs S U → ∃ N, belongs N w ∧ groundSlalomTail w N S H := by
  obtain ⟨z,hz,hz'⟩ := hw.1.1
  obtain ⟨F,hF,hzA⟩ := hu.enumerate_from hw hz' ha
  have hF' : functionOn F w := ⟨U,hF.1⟩
  obtain ⟨H,hH,he⟩ := groundSlalom.diagonal hw hf hg hsq hF'
    (fun _ S hS => hs S (hF.1.value (hF'.domain hS) hS))
  refine ⟨H,hH,?_,?_⟩
  · intro i X Y hX hY y hy
    obtain ⟨b,hb,hb',_⟩ := hg.1.2 i (hH.1.domain hY)
    have hzb : belongs z b := by
      rcases ground_ordinal_compare (hw.member_ordinal hz) (hw.member_ordinal hb) with h|h|h
      · exact h
      · exact (hg.2.1 _ _ hb' (h ▸ hz')).elim
      · exact (hz' _ h).elim
    exact (he _ _ _ hY hb' y).mpr ⟨z,hzb,A,X,hzA,hX,hy⟩
  · intro S hS
    obtain ⟨k,hk,hkS⟩ := hF.2 _ hS
    obtain ⟨l,hl,hkl⟩ := hw.1.2 k hk
    obtain ⟨N,hN,h⟩ := hg.2.2 l hl
    refine ⟨N,hN,?_⟩
    intro i hi hni X Y hX hY y hy
    obtain ⟨b,_,hb',_⟩ := hg.1.2 i hi
    exact (he _ _ _ hY hb' y).mpr
      ⟨k,h i b hb' hni k ((hkl k).mpr (.inr rfl)),S,X,hkS,hX,hy⟩

end Michael.Internal
