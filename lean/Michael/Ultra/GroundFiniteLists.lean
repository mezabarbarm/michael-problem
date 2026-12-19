module

public import Michael.Forcing.GroundSequenceSize
public import Michael.Forcing.GroundUniformize

/-!
# Finite subsets of a countable set in the ground

An embedding in a natural number gives a finite list with repetitions
whose range is the original set. Selecting one such list for each set
in the model embeds finite subsets into the sequence space.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {A w D X f : M}

def groundListRange (f X : M) : Prop :=
  ∀ x, belongs x X ↔ ∃ i, graphAt f i x

def groundListRangeF (f X : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) X.castSucc)
    (exQ (graphAtF f.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundListRange (f X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundListRangeF f X).Realize a v ↔ groundListRange (v f) (v X) := by
  simp only [groundListRangeF,groundListRange,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_iff,realize_belongs,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundFinite.list (hx : groundFinite X w) (hw : omegaSet w) (hs : isSubset X A) :
    ∃ f, groundFiniteSequence f A w ∧ groundListRange f X := by
  by_cases h : ∃ x, belongs x X
  · obtain ⟨d,hd⟩ := h
    obtain ⟨m,hm,E,hE,hi⟩ := hx
    let r := fun i x => graphAt E x i ∨ (x = d ∧ ¬∃ y, graphAt E y i)
    obtain ⟨f,hf,he⟩ := ground_definable_function m X
      (graphAtF 0 3 2 ⊔ (sameF 3 1 ⊓ notQ (exQ (graphAtF 0 4 2)))) ![E,d] r
      (fun _ _ => by
        simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
          BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_same]
        rfl) (by
        intro i _
        by_cases h : ∃ x, graphAt E x i
        · obtain ⟨x,he⟩ := h
          refine ⟨x,.inl he,?_⟩
          rintro y (hy|⟨_,hn⟩)
          · exact hi y x i ⟨hy,he⟩
          · exact (hn ⟨x,he⟩).elim
        · refine ⟨d,.inr ⟨rfl,h⟩,?_⟩
          rintro y (hy|⟨hy,_⟩)
          · exact (h ⟨y,hy⟩).elim
          · exact hy) (by
        rintro i _ x (h|⟨rfl,_⟩)
        · exact (show functionOn E X from ⟨m,hE⟩).domain h
        · exact hd)
    refine ⟨f,⟨m,hm,hf.widen hs⟩,fun x => ⟨?_,?_⟩⟩
    · intro h
      obtain ⟨i,hi,hei,_⟩ := hE.2 x h
      exact ⟨i,(he i hi x).mpr (.inl hei)⟩
    · rintro ⟨i,h⟩
      exact hf.value ((show functionOn f m from ⟨X,hf⟩).domain h) h
  · obtain ⟨o,ho,he⟩ := hw.1.1
    refine ⟨o,⟨o,ho,fun p hp => (he p hp).elim,fun x hx => (he x hx).elim⟩,fun x => ?_⟩
    exact iff_of_false (fun hx => h ⟨x,hx⟩) (fun ⟨_,p,hp,_⟩ => he p hp)

theorem groundFiniteSubsets.countable (hd : groundFiniteSubsets D A w)
    (hw : omegaSet w) (ha : embeds A w) : embeds D w := by
  obtain ⟨T,ht,_⟩ := ground_sequences A hw
  let φ : Code 4 := groundFiniteSequenceF 3 0 1 ⊓ groundListRangeF 3 2
  have hφ (X f : M) : φ.Realize default (Fin.snoc (Fin.snoc ![A,w] X) f) ↔
      groundFiniteSequence f A w ∧ groundListRange f X := by
    simp only [φ,BoundedFormula.realize_inf,realize_groundFiniteSequence,realize_groundListRange]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize D φ ![A,w] (fun X hx => by
    simp only [hφ]
    exact ((hd X).mp hx).2.list hw ((hd X).mp hx).1)
  simp only [hφ] at he
  refine embeds.trans ?_ (ht.countable hw ha)
  refine ground_injection D T (graphAtF 0 1 2) ![F] (graphAt F)
    (fun _ _ => realize_graphAt _ _ _ _ _) (fun _ hx => hF.entry hx)
    (fun X _ f h => (ht f).mpr (he X f h).1) ?_
  exact fun X _ Y _ f hx hy => extensionality fun x =>
    ((he X f hx).2 x).trans ((he Y f hy).2 x).symm

end Michael.Internal
