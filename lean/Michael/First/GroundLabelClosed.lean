module

public import Michael.First.GroundLabels
public import Michael.Forcing.GroundHistoryUnion

/-!
# Coding closed labelling families by internal cylinders

A cylinder is specified by a finite sequence of natural numbers in M.
A closed family is determined by the set of words that it meets.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelHits (P s : M) : Prop :=
  ∃ y, belongs y P ∧ isSubset s y

def groundLabelHitsF (P s : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) P.castSucc ⊓ isSubsetF s.castSucc (Fin.last n))

theorem realize_groundLabelHits (P s : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelHitsF P s).Realize env vec ↔ groundLabelHits (vec P) (vec s) := by
  simp only [groundLabelHitsF, groundLabelHits, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelClosed (w X P : M) : Prop :=
  isSubset P X ∧ ∀ y, belongs y X → (∀ s, groundFiniteSequence s w w → isSubset s y →
    groundLabelHits P s) → belongs y P

def groundLabelClosedF (w X P : Fin n) : Code n :=
  isSubsetF P X ⊓ allQ (impQ (belongsF (Fin.last n) X.castSucc) (impQ (allQ (impQ
    (groundFiniteSequenceF (Fin.last (n+1)) w.castSucc.castSucc w.castSucc.castSucc) (impQ
    (isSubsetF (Fin.last (n+1)) (Fin.last n).castSucc) (groundLabelHitsF P.castSucc.castSucc
    (Fin.last (n+1)))))) (belongsF (Fin.last n) P.castSucc)))

theorem realize_groundLabelClosed (w X P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelClosedF w X P).Realize env vec ↔ groundLabelClosed (vec w) (vec X) (vec P) := by
  simp only [groundLabelClosedF, groundLabelClosed, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_isSubset, realize_belongs,
    realize_groundFiniteSequence, realize_groundLabelHits, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTree (w P T : M) : Prop :=
  ∀ s, belongs s T ↔ groundFiniteSequence s w w ∧ groundLabelHits P s

def groundLabelTreeF (w P T : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc) ((groundFiniteSequenceF (Fin.last n) w.castSucc
    w.castSucc ⊓ groundLabelHitsF P.castSucc (Fin.last n))))

theorem realize_groundLabelTree (w P T : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTreeF w P T).Realize env vec ↔ groundLabelTree (vec w) (vec P) (vec T) := by
  simp only [groundLabelTreeF, groundLabelTree, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs,
    realize_groundFiniteSequence, realize_groundLabelHits, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSlice (P s Q : M) : Prop :=
  ∀ y, belongs y Q ↔ belongs y P ∧ isSubset s y

def groundLabelSliceF (P s Q : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Q.castSucc) ((belongsF (Fin.last n) P.castSucc ⊓ isSubsetF
    s.castSucc (Fin.last n))))

theorem realize_groundLabelSlice (P s Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSliceF P s Q).Realize env vec ↔ groundLabelSlice (vec P) (vec s) (vec Q) := by
  simp only [groundLabelSliceF, groundLabelSlice, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs, realize_isSubset,
    Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X P Q D s t B K κ I C : M}

theorem groundLabelClosed.full (w X : M) : groundLabelClosed w X X :=
  ⟨fun _ h => h,fun _ h _ => h⟩

theorem groundLabelClosed.of_hits (hp : groundLabelClosed w X P)
    (hq : groundLabelClosed w X Q)
    (h : ∀ s, groundFiniteSequence s w w → groundLabelHits P s → groundLabelHits Q s) :
    isSubset P Q :=
  fun y hy => hq.2 y (hp.1 y hy) fun s hs hsy => h s hs ⟨y,hy,hsy⟩

theorem groundLabelTree.mono (h : isSubset P Q) {U : M}
    (ht : groundLabelTree w P t) (hu : groundLabelTree w Q U) : isSubset t U := by
  intro s hs
  obtain ⟨hseq,y,hy,hsy⟩ := (ht s).mp hs
  exact (hu s).mpr ⟨hseq,y,h y hy,hsy⟩

theorem groundLabelTree.subset_iff (hp : groundLabelClosed w X P)
    (hq : groundLabelClosed w X Q) {U : M}
    (ht : groundLabelTree w P t) (hu : groundLabelTree w Q U) :
    isSubset t U ↔ isSubset P Q :=
  ⟨fun h => hp.of_hits hq fun s hs hh => ((hu s).mp (h s ((ht s).mpr ⟨hs,hh⟩))).2,
    fun h => groundLabelTree.mono h ht hu⟩

theorem groundLabelClosed.intersection (hp : groundLabelClosed w X P)
    (hq : groundLabelClosed w X Q) (hd : intersectionSet D P Q) :
    groundLabelClosed w X D := by
  refine ⟨fun y hy => hp.1 y ((hd y).mp hy).1,?_⟩
  intro y hy h
  apply (hd y).mpr
  refine ⟨hp.2 y hy ?_,hq.2 y hy ?_⟩
  · intro s hs hsy
    obtain ⟨z,hz,hsz⟩ := h s hs hsy
    exact ⟨z,((hd z).mp hz).1,hsz⟩
  · intro s hs hsy
    obtain ⟨z,hz,hsz⟩ := h s hs hsy
    exact ⟨z,((hd z).mp hz).2,hsz⟩

variable [M ⊨ ZFC.theory]

theorem ground_label_space (hw : omegaSet w) : ∃ A d X, groundLabelSpace w A d X := by
  obtain ⟨e,he,he'⟩ := hw.1.1
  obtain ⟨o,ho,ho'⟩ := hw.1.2 e he
  obtain ⟨B,hB⟩ := doubleton_exists e o
  have hb : isSubset B w := by
    intro x hx
    rcases (hB x).mp hx with rfl | rfl
    · exact he
    · exact ho
  obtain ⟨A,hA,_⟩ := ground_sequences B hw
  obtain ⟨d,hd⟩ := hA.countable hw (embeds.subset hb)
  obtain ⟨X,hX,_⟩ := ground_functions w w
  exact ⟨A,d,X,hw,⟨e,o,B,he',ho',hB,hA⟩,hd,hX⟩

theorem groundLabelSpace.nonempty (h : groundLabelSpace w A d X) : ∃ y, belongs y X := by
  obtain ⟨y,hy,_⟩ := ground_definable_function w w (sameF 0 1)
    (default : Fin 0 → M) Eq (fun _ _ => realize_same _ _ _ _)
    (fun x _ => ⟨x,rfl,fun _ he => he.symm⟩) (fun _ hx _ he => he ▸ hx)
  exact ⟨y,(h.2.2.2 y).mpr hy⟩

theorem ground_label_tree (hw : omegaSet w) (P : M) : ∃! T, groundLabelTree w P T := by
  obtain ⟨L,hL,_⟩ := ground_sequences w hw
  obtain ⟨T,hT⟩ := ground_separate L (groundLabelHitsF 0 1) ![P]
  have h : groundLabelTree w P T := by
    intro s
    simp only [hT,hL s,realize_groundLabelHits]
    rfl
  exact ⟨T,h,fun _ ht => extensionality fun s => (ht s).trans (h s).symm⟩

/-- Any internal set of closed families embeds into the power set of
the set of finite words. No upper bound on the size of X is assumed. -/
theorem ground_label_codes {L : M} (hw : omegaSet w) (hl : groundSequences L w w)
    (hb : powerSet B L) (hd : ∀ P, belongs P D → groundLabelClosed w X P) :
    embeds D B := by
  refine ground_injection D B (groundLabelTreeF 0 1 2) ![w] (groundLabelTree w)
    (fun _ _ => realize_groundLabelTree _ _ _ _ _) (fun P _ => ground_label_tree hw P) ?_ ?_
  · intro P _ T hT
    exact (hb T).mpr fun s hs => (hl s).mpr ((hT s).mp hs).1
  · intro P hp Q hq T hT hT'
    have h := (groundLabelTree.subset_iff (hd P hp) (hd Q hq) hT hT').mp (fun _ hx => hx)
    have h' := (groundLabelTree.subset_iff (hd Q hq) (hd P hp) hT' hT).mp (fun _ hx => hx)
    exact extensionality fun x => ⟨h x,h' x⟩

theorem groundIndexSystem.closed_labels_small (h : groundIndexSystem w B K κ I C)
    (hd : ∀ P, belongs P D → groundLabelClosed w X P) : embeds D K := by
  obtain ⟨L,hL,_⟩ := ground_sequences w h.omega
  obtain ⟨V,hV⟩ := ground_powerset L
  exact (ground_label_codes h.omega hL hV hd).trans
    (h.sequence_subsets_small (embeds.refl w) hL hV)

theorem ground_label_slice (P s : M) : ∃! Q, groundLabelSlice P s Q := by
  obtain ⟨Q,hQ⟩ := ground_separate P (isSubsetF 0 1) ![s]
  simp only [realize_isSubset] at hQ
  have h : groundLabelSlice P s Q := hQ
  exact ⟨Q,h,fun _ h' => extensionality fun y => (h' y).trans (h y).symm⟩

theorem groundLabelClosed.slice (hp : groundLabelClosed w X P) (hw : omegaSet w)
    (hx : groundFunctions X w w) (hs : groundFiniteSequence s w w)
    (hq : groundLabelSlice P s Q) : groundLabelClosed w X Q := by
  refine ⟨fun y hy => hp.1 y ((hq y).mp hy).1,?_⟩
  intro y hy h
  apply (hq y).mpr
  constructor
  · apply hp.2 y hy
    intro t ht hty
    obtain ⟨z,hz,htz⟩ := h t ht hty
    exact ⟨z,((hq z).mp hz).1,htz⟩
  · obtain ⟨i,hi,hsi⟩ := hs
    obtain ⟨t,ht,htr⟩ := groundFiniteSequence.restrict ((hx y).mp hy)
      (hw.transitive i hi) hi
    obtain ⟨z,hz,htz⟩ := h t ht htr.2
    obtain ⟨hzp,hsz⟩ := (hq z).mp hz
    have hsr : groundRestriction s z i := ⟨⟨w,hsi⟩,hsz⟩
    have htz' : groundRestriction t z i := ⟨htr.1,htz⟩
    exact (hsr.unique (show functionOn z w from ⟨w,(hx z).mp (hp.1 _ hzp)⟩) htz').symm ▸ htr.2

/-- Two finite cylinders meeting the same real are nested. -/
theorem groundLabelSpace.comparable (h : groundLabelSpace w A d X)
    (hs : groundFiniteSequence s w w) (ht : groundFiniteSequence t w w)
    {y : M} (hy : belongs y X) (hsy : isSubset s y) (hty : isSubset t y) :
    isSubset s t ∨ isSubset t s := by
  obtain ⟨i,hi,hsi⟩ := hs
  obtain ⟨j,hj,htj⟩ := ht
  have hr : groundRestriction s y i := ⟨⟨w,hsi⟩,hsy⟩
  have hr' : groundRestriction t y j := ⟨⟨w,htj⟩,hty⟩
  have hf : functionOn y w := ⟨w,(h.2.2.2 y).mp hy⟩
  rcases ground_ordinal_compare (h.1.member_ordinal hi) (h.1.member_ordinal hj) with
    hij | rfl | hji
  · exact .inl (hr.nested hr' hf (h.1.member_ordinal hj |>.1 _ hij)).2
  · exact .inl (hr.nested hr' hf (fun _ hx => hx)).2
  · exact .inr (hr'.nested hr hf (h.1.member_ordinal hi |>.1 _ hji)).2

end Michael.Internal
