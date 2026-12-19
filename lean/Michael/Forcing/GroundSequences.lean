module

public import Michael.Forcing.GroundFiniteBounds
public import Michael.Forcing.GroundHistories

/-! # The internal set of finite sequences and its extension operation -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFiniteSequence (f A w : M) : Prop :=
  ∃ i, belongs i w ∧ functionGraph f i A

def groundFiniteSequenceF (f A w : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) w.castSucc ⊓
    functionGraphF f.castSucc (Fin.last n) A.castSucc)

theorem realize_groundFiniteSequence (f A w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFiniteSequenceF f A w).Realize e v ↔ groundFiniteSequence (v f) (v A) (v w) := by
  simp only [groundFiniteSequenceF,groundFiniteSequence,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundSequences (T A w : M) : Prop :=
  ∀ f, belongs f T ↔ groundFiniteSequence f A w

def groundSequencesF (T A w : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc)
    (groundFiniteSequenceF (Fin.last n) A.castSucc w.castSucc))

theorem realize_groundSequences (T A w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSequencesF T A w).Realize e v ↔ groundSequences (v T) (v A) (v w) := by
  simp only [groundSequencesF,groundSequences,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_groundFiniteSequence,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {A w f g i j a T : M}

theorem ground_sequences (A : M) (hw : omegaSet w) : ∃! T, groundSequences T A w := by
  obtain ⟨B,hB⟩ := ground_pair_bound w A
  obtain ⟨P,hP⟩ := ground_powerset B
  obtain ⟨T,hT⟩ := ground_separate P (groundFiniteSequenceF 2 0 1) ![A,w]
  have ht : groundSequences T A w := by
    intro f
    simp only [hT,realize_groundFiniteSequence]
    refine ⟨And.right,fun hf => ⟨?_,hf⟩⟩
    apply (hP f).mpr
    obtain ⟨i,hi,hf⟩ := hf
    intro p hp
    obtain ⟨j,hj,x,hx,hpair⟩ := hf.1 p hp
    exact hB j (hw.transitive i hi j hj) x hx p hpair
  exact ⟨T,ht,fun U hu => extensionality fun f => (hu f).trans (ht f).symm⟩

theorem functionGraph.domain_unique (hf : functionGraph f i A) {B : M}
    (hg : functionGraph f j B) : i = j := by
  apply extensionality
  intro x
  constructor
  · intro hx
    obtain ⟨y,_,hy,_⟩ := hf.2 x hx
    exact functionOn.domain (f := f) (A := j) ⟨B,hg⟩ hy
  · intro hx
    obtain ⟨y,_,hy,_⟩ := hg.2 x hx
    exact functionOn.domain (f := f) (A := i) ⟨A,hf⟩ hy

theorem ground_append_function (hs : isSuccessor i j) (hf : functionGraph f i A)
    (ha : belongs a A) :
    ∃ g, functionGraph g j A ∧ isSubset f g ∧ graphAt g i a := by
  let r := fun x y => graphAt f x y ∨ (x = i ∧ y = a)
  have dom (x y : M) (h : graphAt f x y) : belongs x i :=
    functionOn.domain (f := f) (A := i) ⟨A,hf⟩ h
  obtain ⟨g,hg,he⟩ := ground_definable_function j A
    (graphAtF 0 3 4 ⊔ (sameF 3 1 ⊓ sameF 4 2)) ![f,i,a] r
    (fun _ _ => by simp only [BoundedFormula.realize_sup,BoundedFormula.realize_inf,
      realize_graphAt,realize_same]; rfl)
    (fun x hx => by
      rcases (hs x).mp hx with hx | he
      · obtain ⟨y,_,hy,hu⟩ := hf.2 x hx
        refine ⟨y,.inl hy,?_⟩
        rintro y' (hy'|⟨he,_⟩)
        · exact hu y' hy'
        · subst x
          exact (ground_not_self i hx).elim
      · subst x
        refine ⟨a,.inr ⟨rfl,rfl⟩,?_⟩
        rintro y (hy|⟨_,hy⟩)
        · exact (ground_not_self i (dom i y hy)).elim
        · exact hy)
    (fun x _ y hy => by
      rcases hy with hy | ⟨_,he⟩
      · exact hf.value (dom x y hy) hy
      · exact he.symm ▸ ha)
  refine ⟨g,hg,?_,(he i ((hs i).mpr (.inr rfl)) a).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro p hp
  obtain ⟨x,hx,y,_,hpair⟩ := hf.1 p hp
  exact (graphAt_iff hpair g).mp ((he x ((hs x).mpr (.inl hx)) y).mpr (.inl ⟨p,hp,hpair⟩))

theorem groundFiniteSequence.append (hw : omegaSet w) (hi : belongs i w)
    (hf : functionGraph f i A) (ha : belongs a A) :
    ∃ j g, belongs j w ∧ isSuccessor i j ∧ functionGraph g j A ∧
      isSubset f g ∧ graphAt g i a := by
  obtain ⟨j,hj,hs⟩ := hw.1.2 i hi
  obtain ⟨g,hg,hfg,hga⟩ := ground_append_function hs hf ha
  exact ⟨j,g,hj,hs,hg,hfg,hga⟩

theorem groundFiniteSequence.restrict (hf : functionGraph f i A)
    (hji : isSubset j i) (hj : belongs j w) :
    ∃ g, groundFiniteSequence g A w ∧ groundRestriction g f j := by
  obtain ⟨g,hg,hgf⟩ := ground_graph_restrict f j A (fun x hx => by
    obtain ⟨y,hy,hxy,_⟩ := hf.2 x (hji x hx)
    exact ⟨y,hy,hxy⟩) (fun x hx _ _ => hf.single (hji x hx))
  exact ⟨g,⟨j,hj,hg⟩,⟨⟨A,hg⟩,hgf⟩⟩

theorem groundSequences.empty (hw : omegaSet w) (hT : groundSequences T A w)
    (he : isEmptySet f) : belongs f T := by
  obtain ⟨i,hi,he'⟩ := hw.1.1
  apply (hT f).mpr
  exact ⟨i,hi,⟨fun p hp => (he p hp).elim,fun x hx => (he' x hx).elim⟩⟩

end Michael.Internal
