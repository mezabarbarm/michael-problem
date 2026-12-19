module

public import Michael.Forcing.GroundFormulaImage
import all BooleanValuedAnalysis.SetTheory.ZF.ChoiceAxiom

/-!
# Choice functions inside a prescribed ground structure

The choice-set formulation of the object axiom is applied to a family
of disjoint tagged sets. The resulting selector is a set in the ground
model, rather than an external choice function on its carrier.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M]

def choiceFamily (A : M) : Prop :=
  (∀ x, belongs x A → ∃ y, belongs y x) ∧
    ∀ x, belongs x A → ∀ y, belongs y A → x = y ∨ ∀ z, belongs z x → ¬ belongs z y

def choiceSet (C A : M) : Prop :=
  ∀ x, belongs x A → ∃ y, (belongs y x ∧ belongs y C) ∧
    ∀ z, belongs z x ∧ belongs z C → z = y

theorem ground_choice_realize :
    (M ⊨ ZF.choice) ↔ ∀ A : M, choiceFamily A → ∃ C, choiceSet C A := by
  let ne : Code 1 := allQ (impQ (belongsF 1 0) (exQ (belongsF 2 1)))
  let dis : Code 3 := sameF 1 2 ⊔ allQ (impQ (belongsF 3 1) (notQ (belongsF 3 2)))
  let dj : Code 1 := allQ (impQ (belongsF 1 0) (allQ (impQ (belongsF 2 0) dis)))
  let pt : Code 4 := (belongsF 3 2 ⊓ belongsF 3 1) ⊓
    allQ (impQ (belongsF 4 2 ⊓ belongsF 4 1) (sameF 4 3))
  let cs : Code 2 := allQ (impQ (belongsF 2 0) (exQ pt))
  change (allQ (impQ (ne ⊓ dj) (exQ cs))).Realize (default : Empty → M) default ↔ _
  simp only [ne, dis, dj, pt, cs, allQ, exQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, realize_belongs, realize_same]
  rfl

variable [hz : M ⊨ ZFC.theory]

theorem ground_choice_set {A : M} (hA : choiceFamily A) : ∃ C, choiceSet C A := by
  exact ground_choice_realize.mp
    (hz.realize_of_mem ZF.choice (ZFC.IsAxiom.choice)) A hA

def taggedSet (T S : M) : Prop :=
  ∀ p, belongs p T ↔ ∃ x, belongs x S ∧ pairCode p S x

def taggedSetF {n : ℕ} (T S : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc)
    (exQ (belongsF (Fin.last (n+1)) S.castSucc.castSucc ⊓
      pairCodeF (Fin.last n).castSucc S.castSucc.castSucc (Fin.last (n+1)))))

omit hz in
theorem realize_taggedSet {n : ℕ} (T S : Fin n) (v : Fin n → M) :
    (taggedSetF T S).Realize default v ↔ taggedSet (v T) (v S) := by
  simp only [taggedSetF, taggedSet, allQ, exQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_belongs, realize_pairCode, Fin.snoc_last, Fin.snoc_castSucc]

theorem taggedSet.exists_unique (S : M) : ∃! T, taggedSet T S := by
  obtain ⟨K,hK⟩ := doubleton_exists S S
  obtain ⟨D,hD⟩ := ground_pair_bound K S
  obtain ⟨T,hT⟩ := ground_separate D
    (exQ (belongsF 2 0 ⊓ pairCodeF 1 0 2)) ![S]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_pairCode] at hT
  have ht : taggedSet T S := by
    intro p
    refine (hT p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,hp⟩ := h
    exact hD S ((hK S).mpr (.inl rfl)) x hx p hp
  exact ⟨T,ht,fun T' ht' => extensionality fun p => (ht' p).trans (ht p).symm⟩

/-- The selector for every nonempty internal subset of U is itself internal. -/
theorem ground_choice_subsets (U : M) :
    ∃ c, (∀ S x, graphAt c S x → isSubset S U ∧ belongs x S) ∧
      ∀ S, isSubset S U → (∃ x, belongs x S) → ∃! x, graphAt c S x := by
  classical
  obtain ⟨Q,hQ⟩ := ground_powerset U
  obtain ⟨D,hD⟩ := ground_separate Q (exQ (belongsF 1 0)) (default : Fin 0 → M)
  simp only [exQ, BoundedFormula.realize_ex, realize_belongs] at hD
  have hd : ∀ S, belongs S D ↔ isSubset S U ∧ ∃ x, belongs x S := by
    intro S
    exact (hD S).trans (and_congr_left' (hQ S))
  obtain ⟨A,hA⟩ := ground_image D (taggedSetF 1 0) (default : Fin 0 → M)
    (fun S _ => by
      simp only [realize_taggedSet]
      change ∃! T, taggedSet T S
      exact taggedSet.exists_unique S)
  simp only [realize_taggedSet] at hA
  have ha : ∀ T, belongs T A ↔ ∃ S, belongs S D ∧ taggedSet T S := hA
  have hf : choiceFamily A := by
    constructor
    · intro T hT
      obtain ⟨S,hS,ht⟩ := (ha T).mp hT
      obtain ⟨x,hx⟩ := ((hd S).mp hS).2
      obtain ⟨p,hp⟩ := pairCode_exists S x
      exact ⟨p,(ht p).mpr ⟨x,hx,hp⟩⟩
    · intro T hT W hW
      obtain ⟨S,_,ht⟩ := (ha T).mp hT
      obtain ⟨B,_,hw⟩ := (ha W).mp hW
      by_cases hSB : S = B
      · subst B
        exact .inl (extensionality fun p => (ht p).trans (hw p).symm)
      · right
        intro p hp hp'
        obtain ⟨x,_,hx⟩ := (ht p).mp hp
        obtain ⟨y,_,hy⟩ := (hw p).mp hp'
        exact hSB (hx.inj hy).1
  obtain ⟨C,hC⟩ := ground_choice_set hf
  obtain ⟨c,hc⟩ := ground_graph Q U (belongsF 2 1 ⊓ graphAtF 0 1 2) ![C]
  simp only [BoundedFormula.realize_inf, realize_belongs, realize_graphAt] at hc
  have hgraph : ∀ S x, graphAt c S x ↔ isSubset S U ∧ belongs x S ∧ graphAt C S x := by
    intro S x
    constructor
    · rintro ⟨p,hp,hpx⟩
      obtain ⟨S',hS,y,_,⟨hy,hCy⟩,hp'⟩ := (hc p).mp hp
      obtain ⟨rfl,rfl⟩ := hpx.inj hp'
      exact ⟨(hQ _).mp hS,hy,hCy⟩
    · rintro ⟨hS,hx,hCx⟩
      obtain ⟨p,hp⟩ := pairCode_exists S x
      exact ⟨p,(hc p).mpr ⟨S,(hQ S).mpr hS,x,hS x hx,⟨hx,hCx⟩,hp⟩,hp⟩
  refine ⟨c,fun S x h => ⟨((hgraph S x).mp h).1,((hgraph S x).mp h).2.1⟩,?_⟩
  intro S hS hne
  obtain ⟨T,ht,_⟩ := taggedSet.exists_unique S
  have hTA : belongs T A := (ha T).mpr ⟨S,(hd S).mpr ⟨hS,hne⟩,ht⟩
  obtain ⟨p,⟨hpT,hpC⟩,hpuniq⟩ := hC T hTA
  obtain ⟨x,hx,hpx⟩ := (ht p).mp hpT
  refine ⟨x,(hgraph S x).mpr ⟨hS,hx,p,hpC,hpx⟩,?_⟩
  intro y hy
  obtain ⟨_,hyS,q,hqC,hqy⟩ := (hgraph S y).mp hy
  have he : q = p := hpuniq q ⟨(ht q).mpr ⟨y,hyS,hqy⟩,hqC⟩
  subst q
  exact (hqy.inj hpx).2

end Michael.Internal
