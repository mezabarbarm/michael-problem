module

public import Michael.Model.GroundTailFactorThreadRealize
public import Michael.Forcing.GroundRelativeLaverPredensityOrders

/-!
# Descending and reading rows using mixed conditions

The predicate obtained from one local advance is enough to compare
two realizations in the long separative preorder. All statements live
in the same model and use only projections of orders, not a history
presentation. They can thus be applied inside the original quotient.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {S L P R Q Z π σ τ U p q x y V V' b B W n H D : M}

omit [M ⊨ ZFC.theory] in
theorem groundThreadRealization.test (h : groundThreadRealization L R π p V x)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L) {u : M}
    (hu : graphAt L u x) :
    ∃ v d s, graphAt L v u ∧ graphAt π v d ∧ graphAt V d s ∧ graphAt L v s := by
  obtain ⟨a,_,ha,_⟩ := hπ.graph.2 _ (hl.2.1 _ _ hu).1
  obtain ⟨v,d,s,hvu,hvd,hds,he⟩ := h.2 u a ha (hπ.mono ha h.1 hu)
  exact ⟨v,d,s,hvu,hvd,hds,he.mp (hl.2.2 _ _ _ hvu hu)⟩

omit [M ⊨ ZFC.theory] in
theorem groundThreadRealization.below (h : groundThreadRealization L R π p V x)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hread : ∀ d s, graphAt V d s → graphAt L s b) :
    ∀ u, graphAt L u x → groundCompatible L u b := by
  intro u hu
  obtain ⟨v,d,s,hvu,_,hds,hvs⟩ := h.test hπ hl hu
  exact ⟨v,hvu,hl.2.2 _ _ _ hvs (hread d s hds)⟩

omit [M ⊨ ZFC.theory] in
/-- The last clause of `groundWordTables.advance_orders` yields descent
of the real mixed conditions, without nested generic extensions. -/
theorem groundThreadRealization.descend (h : groundThreadRealization L R π p V x)
    (h' : groundThreadRealization L Z σ q V' y)
    (hl : preorderOn S L) (hr : preorderOn P R)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hc : ∀ u v a, graphAt σ u v → graphAt τ v a → graphAt π u a)
    (hqp : graphAt τ q p) (hv : groundThread P R π U V)
    (hlink : ∀ d s a, graphAt Z d q → graphAt V' d s → graphAt τ d a →
        ∃ r, graphAt V a r ∧ graphAt L s r) :
    ∀ u, graphAt L u y → groundCompatible L u x := by
  intro u hu
  obtain ⟨v,d,s,hvu,hvd,hds,hvs⟩ := h'.test hσ hl hu
  have hdq := hσ.mono hvd h'.1 (hl.2.2 _ _ _ hvu hu)
  obtain ⟨a,_,hda,_⟩ := hτ.graph.2 d (hσ.graph.value (hl.2.1 _ _ hvu).1 hvd)
  obtain ⟨r,har,hsr⟩ := hlink d s a hdq hds hda
  have hva := hc v d a hvd hda
  obtain ⟨w,l,t,hwv,hwl,hlt,hiff⟩ := h.2 v a hva (hτ.mono hda hqp hdq)
  have hla := hπ.mono hwl hva hwv
  obtain rfl := hv.2.2.2.1 _ _ _ _ har hlt ⟨l,hla,hr.1 l (hr.2.1 _ _ hla).1⟩
  exact ⟨w,hl.2.2 _ _ _ hwv hvu,hiff.mpr (hl.2.2 _ _ _ hwv (hl.2.2 _ _ _ hvs hsr))⟩

omit [M ⊨ ZFC.theory] in
/-- Only values read by the thread are used. Extension below the
original decision condition suffices; the table need not be open. -/
theorem groundThreadRealization.row (h : groundThreadRealization L R π p V x)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hrow : groundDecisionRow L b B W n)
    (hread : ∀ d s, graphAt V d s → ∃ z, belongs z H ∧ groundRowBelow L b B W n s z)
    (hy : graphAt L y b) (hyx : graphAt L y x)
    (hd : groundPossibilities L y B W n D) : isSubset D H := by
  intro a ha
  obtain ⟨u,huy,hB,hd'⟩ := (hd a).mp ha
  obtain ⟨v,d,s,hvu,_,hds,hvs⟩ := h.test hπ hl (hl.2.2 _ _ _ huy hyx)
  obtain ⟨z,hz,t,hst,hdec⟩ := hread _ _ hds
  have he := hrow.1 u a t z ⟨hl.2.2 _ _ _ huy hy,hB,hd'⟩ hdec
    ⟨v,hvu,hl.2.2 _ _ _ hvs hst⟩
  exact he.symm ▸ hz

def groundThreadRealizationF {a : ℕ} (L R π p V x : Fin a) : Code a := groundReindex
  (graphAtF 2 5 3 ⊓ allQ (allQ (impQ (graphAtF 2 6 7) (impQ (graphAtF 1 7 3)
    (exQ (exQ (exQ (graphAtF 0 8 6 ⊓ (graphAtF 2 8 9 ⊓
      (graphAtF 4 9 10 ⊓ iffQ (graphAtF 0 8 5) (graphAtF 0 8 10))))))))))) ![L,R,π,p,V,x]

omit [M ⊨ ZFC.theory] in
theorem realize_groundThreadRealization {a : ℕ} (L R π p V x : Fin a) (e : Empty → M) (v : Fin a → M) :
    (groundThreadRealizationF L R π p V x).Realize e v ↔
      groundThreadRealization (v L) (v R) (v π) (v p) (v V) (v x) := by
  simp only [groundThreadRealizationF,groundThreadRealization,realize_groundReindex,allQ,impQ,
    exQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_graphAt]
  rfl

end Michael.Internal
