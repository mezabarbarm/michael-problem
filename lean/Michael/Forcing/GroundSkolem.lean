module

public import Michael.Forcing.GroundClosure
public import Michael.Forcing.GroundSequenceSize
public import Michael.Forcing.GroundCountable
public import Michael.Forcing.GroundOrdinalRecursion

/-!
# Countable closure under operations on finite sequences

An operation is any internal relation on finite tuples with countable
rows. Internal recursion on ω forms the increasing layers. An arbitrary
internal finite tuple in their union already occurs in a single layer.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundOpRow (w A F t B : M) : Prop :=
  embeds B w ∧ ∀ y, graphAt F t y → belongs y A ∧ belongs y B

def groundOpRowF (w A F t B : Fin n) : Code n :=
  embedsF B w ⊓ allQ (impQ (graphAtF F.castSucc t.castSucc (Fin.last n)) ((belongsF (Fin.last n)
    A.castSucc ⊓ belongsF (Fin.last n) B.castSucc)))

theorem realize_groundOpRow (w A F t B : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpRowF w A F t B).Realize env vec ↔ groundOpRow (vec w) (vec A) (vec F) (vec t) (vec B)
      := by
  simp only [groundOpRowF, groundOpRow, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_embeds, realize_graphAt,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundOpSmall (w A F : M) : Prop :=
  ∀ t, groundFiniteSequence t A w → ∃ B, groundOpRow w A F t B

def groundOpSmallF (w A F : Fin n) : Code n :=
  allQ (impQ (groundFiniteSequenceF (Fin.last n) A.castSucc w.castSucc) (exQ (groundOpRowF
    w.castSucc.castSucc A.castSucc.castSucc F.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1)))))

theorem realize_groundOpSmall (w A F : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpSmallF w A F).Realize env vec ↔ groundOpSmall (vec w) (vec A) (vec F) := by
  simp only [groundOpSmallF, groundOpSmall, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_groundFiniteSequence,
    realize_groundOpRow, Fin.snoc_last, Fin.snoc_castSucc]

def groundOpClosed (w F V : M) : Prop :=
  ∀ t, groundFiniteSequence t V w → ∀ y, graphAt F t y → belongs y V

def groundOpClosedF (w F V : Fin n) : Code n :=
  allQ (impQ (groundFiniteSequenceF (Fin.last n) V.castSucc w.castSucc) (allQ (impQ (graphAtF
    F.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (belongsF (Fin.last (n+1))
    V.castSucc.castSucc))))

theorem realize_groundOpClosed (w F V : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpClosedF w F V).Realize env vec ↔ groundOpClosed (vec w) (vec F) (vec V) := by
  simp only [groundOpClosedF, groundOpClosed, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_groundFiniteSequence, realize_graphAt, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundOpAdds (w F B y : M) : Prop :=
  belongs y B ∨ ∃ t, groundFiniteSequence t B w ∧ graphAt F t y

def groundOpAddsF (w F B y : Fin n) : Code n :=
  belongsF y B ⊔ exQ (groundFiniteSequenceF (Fin.last n) B.castSucc w.castSucc ⊓ graphAtF
    F.castSucc (Fin.last n) y.castSucc)

theorem realize_groundOpAdds (w F B y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpAddsF w F B y).Realize env vec ↔ groundOpAdds (vec w) (vec F) (vec B) (vec y) := by
  simp only [groundOpAddsF, groundOpAdds, exQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_belongs,
    realize_groundFiniteSequence, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundOpStage (w A F U g V : M) : Prop :=
  ∀ y, belongs y V ↔ belongs y A ∧ (belongs y U ∨ ∃ i B, graphAt g i B ∧ groundOpAdds w F B y)

def groundOpStageF (w A F U g V : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) V.castSucc) ((belongsF (Fin.last n) A.castSucc ⊓ (belongsF
    (Fin.last n) U.castSucc ⊔ exQ (exQ (graphAtF (l3 g) (Fin.last (n+1)).castSucc (Fin.last (n+2))
    ⊓ groundOpAddsF (l3 w) (l3 F) (Fin.last (n+2)) (Fin.last n).castSucc.castSucc))))))

theorem realize_groundOpStage (w A F U g V : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpStageF w A F U g V).Realize env vec ↔ groundOpStage (vec w) (vec A) (vec F) (vec U)
      (vec g) (vec V) := by
  simp only [groundOpStageF, groundOpStage, allQ, iffQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, realize_belongs, realize_graphAt, realize_groundOpAdds,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundOpCap (w F B C : M) : Prop :=
  embeds C w ∧ ∀ y, groundOpAdds w F B y → belongs y C

def groundOpCapF (w F B C : Fin n) : Code n :=
  embedsF C w ⊓ allQ (impQ (groundOpAddsF w.castSucc F.castSucc B.castSucc (Fin.last n)) (belongsF
    (Fin.last n) C.castSucc))

theorem realize_groundOpCap (w F B C : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpCapF w F B C).Realize env vec ↔ groundOpCap (vec w) (vec F) (vec B) (vec C) := by
  simp only [groundOpCapF, groundOpCap, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_embeds, realize_groundOpAdds,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundOpIndex (G t i k : M) : Prop :=
  ∃ y B, graphAt t i y ∧ graphAt G k B ∧ belongs y B

def groundOpIndexF (G t i k : Fin n) : Code n :=
  exQ (exQ (graphAtF t.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF
    G.castSucc.castSucc k.castSucc.castSucc (Fin.last (n+1)) ⊓ belongsF (Fin.last n).castSucc
    (Fin.last (n+1)))))

theorem realize_groundOpIndex (G t i k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOpIndexF G t i k).Realize env vec ↔ groundOpIndex (vec G) (vec t) (vec i) (vec k) := by
  simp only [groundOpIndexF, groundOpIndex, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, realize_belongs, Fin.snoc_last,
    Fin.snoc_castSucc]

variable {w A F U V B C g G i j t k y : M}

theorem groundFiniteSequence.widen (ht : groundFiniteSequence t B w)
    (hb : isSubset B A) : groundFiniteSequence t A w := by
  obtain ⟨i,hi,hf⟩ := ht
  exact ⟨i,hi,hf.widen hb⟩

variable [M ⊨ ZFC.theory]

/-- Convert a definable rule with countable fibres to a single operation. -/
theorem groundOpSmall.of_formula (hw : omegaSet w) (A : M) (φ : Code (n+2)) (v : Fin n → M)
    (r : M → M → Prop)
    (hr : ∀ t y, φ.Realize default (Fin.snoc (Fin.snoc v t) y) ↔ r t y)
    (hb : ∀ t, groundFiniteSequence t A w →
      ∃ B, embeds B w ∧ ∀ y, r t y → belongs y A ∧ belongs y B) :
    ∃ F, groundOpSmall w A F ∧ ∀ t, groundFiniteSequence t A w → ∀ y,
      graphAt F t y ↔ r t y := by
  obtain ⟨T,hT,_⟩ := ground_sequences A hw
  obtain ⟨F,hF⟩ := ground_graph T A φ v
  simp only [hr] at hF
  have eq (t : M) (ht : groundFiniteSequence t A w) (y : M) :
      graphAt F t y ↔ r t y := by
    constructor
    · rintro ⟨p,hp,hpair⟩
      obtain ⟨_,_,_,_,h,hpair'⟩ := (hF p).mp hp
      obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
      exact h
    · intro hy
      obtain ⟨_,_,hb⟩ := hb _ ht
      obtain ⟨p,hp⟩ := pairCode_exists t y
      exact ⟨p,(hF p).mpr ⟨t,(hT t).mpr ht,y,(hb _ hy).1,hy,hp⟩,hp⟩
  refine ⟨F,?_,eq⟩
  intro t ht
  obtain ⟨B,hB,hb⟩ := hb _ ht
  exact ⟨B,hB,fun y hy => hb y ((eq t ht y).mp hy)⟩

theorem groundOpSmall.cap (hw : omegaSet w) (hf : groundOpSmall w A F)
    (hb : isSubset B A) (hc : embeds B w) : ∃ C, groundOpCap w F B C := by
  obtain ⟨T,hT,_⟩ := ground_sequences B hw
  obtain ⟨H,hH,he⟩ := ground_uniformize T (groundOpRowF 0 1 2 3 4) ![w,A,F] (by
    intro t ht
    simp only [realize_groundOpRow]
    exact hf _ (((hT _).mp ht).widen hb))
  simp only [realize_groundOpRow] at he
  obtain ⟨D,hD⟩ := ground_separate A (exQ (groundFiniteSequenceF 4 0 1 ⊓ graphAtF 2 4 3)) ![B,w,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundFiniteSequence,realize_graphAt] at hD
  have hd : embeds D w := by
    apply embeds_indexed_union_omega hw (hT.countable hw hc) hH
      (fun t _ E ht => (he t E ht).1)
    intro y hy
    obtain ⟨_,t,ht,hyt⟩ := (hD y).mp hy
    obtain ⟨E,htE,_⟩ := hH.entry ((hT _).mpr ht)
    exact ⟨t,(hT _).mpr ht,E,htE,((he _ _ htE).2 _ hyt).2⟩
  obtain ⟨C,hC⟩ := ground_union₂ B D
  refine ⟨C,embeds_union_omega hw hc hd (fun y hy => (hC y).mp hy),?_⟩
  rintro y (hy | ⟨t,ht,hy⟩)
  · exact (hC y).mpr (.inl hy)
  · obtain ⟨_,_,hrow⟩ := hf _ (ht.widen hb)
    exact (hC y).mpr (.inr ((hD _).mpr ⟨(hrow y hy).1,t,ht,hy⟩))

theorem ground_op_stage (w A F U g : M) : ∃! V, groundOpStage w A F U g V := by
  obtain ⟨V,hV⟩ := ground_separate A
    (belongsF 4 0 ⊔ exQ (exQ (graphAtF 1 5 6 ⊓ groundOpAddsF 2 3 6 4))) ![U,g,w,F]
  have hv : groundOpStage w A F U g V := by
    intro y
    simp only [hV,BoundedFormula.realize_sup,exQ,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundOpAdds]
    rfl
  exact ⟨V,hv,fun _ h => extensionality fun y => (h y).trans (hv y).symm⟩

theorem groundOpStage.small (hw : omegaSet w) (hf : groundOpSmall w A F)
    (hu : embeds U w) (hi : belongs i w) (hg : functionOn g i)
    (hsmall : ∀ j B, graphAt g j B → isSubset B A ∧ embeds B w)
    (hv : groundOpStage w A F U g V) : isSubset V A ∧ embeds V w := by
  have hva : isSubset V A := fun y hy => ((hv y).mp hy).1
  obtain ⟨D,hD⟩ := ground_separate V (notQ (belongsF 1 0)) ![U]
  simp only [notQ,BoundedFormula.realize_not,realize_belongs] at hD
  obtain ⟨H,hH,he⟩ := ground_uniformize i
    (exQ (graphAtF 0 3 5 ⊓ groundOpCapF 1 2 5 4)) ![g,w,F] (by
      intro j hj
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundOpCap]
      obtain ⟨B,hb,_⟩ := hg.entry hj
      obtain ⟨C,hc⟩ := hf.cap hw (hsmall _ _ hb).1 (hsmall _ _ hb).2
      exact ⟨C,B,hb,hc⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundOpCap] at he
  have hd : embeds D w := by
    apply embeds_indexed_union_omega hw (embeds.subset (hw.transitive _ hi)) hH
    · intro j _ C hc
      obtain ⟨_,_,hb⟩ := he _ _ hc
      exact hb.1
    · intro y hy
      obtain ⟨hy,hn⟩ := (hD _).mp hy
      obtain ⟨j,B,hb,hadd⟩ := ((hv _).mp hy).2.resolve_left hn
      have hj := hg.domain hb
      obtain ⟨C,hc,_⟩ := hH.entry hj
      obtain ⟨B',hb',_,hcap⟩ := he _ _ hc
      obtain rfl := hg.single hb hb'
      exact ⟨j,hj,C,hc,hcap y hadd⟩
  exact ⟨hva,embeds_union_omega hw hu hd fun y hy =>
    or_iff_not_imp_left.mpr (fun hn => (hD _).mpr ⟨hy,hn⟩)⟩

/-- Each level contains the initial set and all outputs on each earlier level. -/
def groundOpLayers (w A F U G : M) : Prop :=
  functionOn G w ∧ ∀ i V, graphAt G i V →
    ∃ g, functionOn g i ∧ isSubset g G ∧ groundOpStage w A F U g V

theorem ground_op_layers (hw : omegaSet w) (A F U : M) : ∃ G, groundOpLayers w A F U G := by
  let φ : Code 7 := groundOpStageF 0 1 2 3 5 6
  have eq (i g V : M) : groundStep φ ![w,A,F,U] i g V ↔ groundOpStage w A F U g V :=
    realize_groundOpStage _ _ _ _ _ _ _ _
  obtain ⟨G,⟨hg,he⟩,_⟩ := ground_ordinal_recursion w hw.ordinal φ ![w,A,F,U] (by
    intro i _ g _
    simp only [eq]
    exact ground_op_stage _ _ _ _ _)
  exact ⟨G,hg,fun i V hV => by
    obtain ⟨g,hg,hg',hv⟩ := he _ _ hV
    exact ⟨g,hg,hg',(eq _ _ _).mp hv⟩⟩

theorem groundOpLayers.small (hw : omegaSet w) (hf : groundOpSmall w A F)
    (hu : embeds U w) (hg : groundOpLayers w A F U G) (hV : graphAt G i V) :
    isSubset V A ∧ embeds V w := by
  let φ : Code 4 := impQ (belongsF 3 0) (allQ (impQ (graphAtF 1 3 4)
    (isSubsetF 4 2 ⊓ embedsF 4 0)))
  have ind := ground_ordinal_induction φ ![w,G,A]
  simp only [φ,impQ,allQ,BoundedFormula.realize_imp,BoundedFormula.realize_all,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_isSubset,
    realize_embeds] at ind
  have hi := hg.1.domain hV
  apply ind _ i (hw.member_ordinal hi) hi V hV
  intro j _ ih hj B hb
  obtain ⟨g,hg',hs,hstage⟩ := hg.2 _ _ hb
  apply hstage.small hw hf hu hj hg'
  intro k C hc
  have hk := hg'.domain hc
  exact ih k hk (hw.transitive _ hj _ hk) C (hc.mono hs)

theorem groundOpLayers.later (hg : groundOpLayers w A F U G)
    (hi : graphAt G i B) (hj : graphAt G j C) (hij : belongs i j)
    (ha : belongs y A) (hy : groundOpAdds w F B y) : belongs y C := by
  obtain ⟨g,hg',hs,hstage⟩ := hg.2 _ _ hj
  obtain ⟨V,hv,_⟩ := hg'.entry hij
  obtain rfl := hg.1.single hi (hv.mono hs)
  exact (hstage _).mpr ⟨ha,.inr ⟨i,B,hv,hy⟩⟩

/-- A tuple from the union is already a tuple from one of its layers. -/
theorem groundOpLayers.tuple (hw : omegaSet w) (hg : groundOpLayers w A F U G)
    (hv : ∀ y, belongs y V ↔ ∃ i B, graphAt G i B ∧ belongs y B)
    (hva : isSubset V A) (ht : groundFiniteSequence t V w) :
    ∃ k C, graphAt G k C ∧ groundFiniteSequence t C w := by
  obtain ⟨i,hi,ht⟩ := ht
  obtain ⟨f,hf,he⟩ := ground_uniformize i (groundOpIndexF 0 1 2 3) ![G,t] (by
    intro j hj
    simp only [realize_groundOpIndex]
    obtain ⟨y,hy,hjy,_⟩ := ht.2 j hj
    obtain ⟨l,B,hb,hyb⟩ := (hv _).mp hy
    exact ⟨l,y,B,hjy,hb,hyb⟩)
  simp only [realize_groundOpIndex] at he
  have hfw : functionGraph f i w := by
    apply hf.bounded_by
    intro j l hfl
    obtain ⟨_,_,_,hb,_⟩ := he _ _ hfl
    exact hg.1.domain hb
  obtain ⟨k,hk,hb⟩ := hw.finite_values_bounded hi hfw
  obtain ⟨C,hC,_⟩ := hg.1.entry hk
  refine ⟨k,C,hC,i,hi,(show functionOn t i from ⟨V,ht⟩).bounded_by ?_⟩
  intro j y hty
  have hj := functionOn.domain (f := t) (A := i) ⟨V,ht⟩ hty
  obtain ⟨l,hfl,_⟩ := hf.entry hj
  obtain ⟨y',B,hjy,hB,hyb⟩ := he _ _ hfl
  obtain rfl := ht.single hj hty hjy
  exact hg.later hB hC (hb j l hj hfl) (hva y (ht.value hj hty)) (.inl hyb)

/-- Countable closure for a relation with countably many outputs per tuple.
The operation may depend on every entry of an internally finite tuple. -/
theorem groundOpSmall.close (hw : omegaSet w) (hf : groundOpSmall w A F)
    (hu : isSubset U A) (hc : embeds U w) :
    ∃ V, isSubset U V ∧ isSubset V A ∧ embeds V w ∧ groundOpClosed w F V := by
  obtain ⟨G,hg⟩ := ground_op_layers hw A F U
  obtain ⟨V,hV⟩ := ground_separate A (exQ (exQ (graphAtF 0 2 3 ⊓ belongsF 1 3))) ![G]
  have hv (y : M) : belongs y V ↔ ∃ i B, graphAt G i B ∧ belongs y B := by
    simp only [hV,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,B,hb,hy⟩ := h
    exact (hg.small hw hf hc hb).1 y hy
  have hva : isSubset V A := fun y hy => ((hV y).mp hy).1
  refine ⟨V,?_,hva,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,_⟩ := hw.1.1
    obtain ⟨B,hb,_⟩ := hg.1.entry hi
    obtain ⟨_,_,_,hs⟩ := hg.2 _ _ hb
    exact (hv _).mpr ⟨i,B,hb,(hs _).mpr ⟨hu _ hy,.inl hy⟩⟩
  · apply embeds_indexed_union_omega hw (embeds.refl w) hg.1
      (fun _ _ _ hb => (hg.small hw hf hc hb).2)
    intro y hy
    obtain ⟨i,B,hb,hy⟩ := (hv _).mp hy
    exact ⟨i,hg.1.domain hb,B,hb,hy⟩
  · intro t ht y hy
    obtain ⟨_,_,hrow⟩ := hf t (ht.widen hva)
    obtain ⟨k,C,hC,ht'⟩ := hg.tuple hw hv hva ht
    obtain ⟨j,hj,hs⟩ := hw.1.2 k (hg.1.domain hC)
    obtain ⟨B,hB,_⟩ := hg.1.entry hj
    exact (hv _).mpr ⟨j,B,hB,hg.later hC hB ((hs _).mpr (.inr rfl))
      (hrow y hy).1 (.inr ⟨t,ht',hy⟩)⟩

end Michael.Internal
