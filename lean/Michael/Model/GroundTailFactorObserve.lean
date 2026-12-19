module

public import Michael.Model.GroundTailFactorAdjust
public import Michael.Model.GroundTailFactorThreadStep

/-!
# A normalized mixed observation of an internal reading

The adjustment is allowed to change only coordinates below γ.
As a result, a link between two reading relations, not an assumed
order between two full histories, yields the required fusion move.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {S L P R Q Z π σ τ U p q x y V V' b B W n H D γ δ i j w : M}

/-- An observation is below b literally, and its tail after γ agrees
with a mixture realizing (p,V) in the long order. -/
def groundTailObservation (L γ b R π p V y : M) : Prop :=
  ∃ x, groundThreadRealization L R π p V x ∧ groundTailAdjustment L γ b x y

def groundTailObservationF {a : ℕ} (L γ b R π p V y : Fin a) : Code a := groundReindex
  (exQ (groundThreadRealizationF 0 3 4 5 6 8 ⊓ groundTailAdjustmentF 0 1 2 8 7))
  ![L,γ,b,R,π,p,V,y]

omit [M ⊨ ZFC.theory] in
theorem realize_groundTailObservation {a : ℕ} (L γ b R π p V y : Fin a) (e : Empty → M) (v : Fin a → M) :
    (groundTailObservationF L γ b R π p V y).Realize e v ↔
      groundTailObservation (v L) (v γ) (v b) (v R) (v π) (v p) (v V) (v y) := by
  simp only [groundTailObservationF,groundTailObservation,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundThreadRealization,
    realize_groundTailAdjustment]
  rfl

omit [M ⊨ ZFC.theory] in
theorem groundTailObservation.le (h : groundTailObservation L γ b R π p V y) :
    graphAt L y b := by
  obtain ⟨_,_,hy⟩ := h
  exact hy.1

theorem groundTailObservation.move
    (h : groundTailObservation L γ b R π p V x)
    (h' : groundTailObservation L γ b Z σ q V' y)
    (hl : preorderOn S L) (hr : preorderOn P R)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hp : groundHistoryProjection π S P i)
    (hc : ∀ u v a, graphAt σ u v → graphAt τ v a → graphAt π u a)
    (hqp : graphAt τ q p) (hv : groundThread P R π U V)
    (hlink : ∀ d s a, graphAt Z d q → graphAt V' d s → graphAt τ d a →
        ∃ r, graphAt V a r ∧ graphAt L s r)
    (hij : belongs i j) (hx : functionOn x δ) :
    groundTailMove L γ i x j y := by
  obtain ⟨x',tx,ax⟩ := h
  obtain ⟨y',ty,ay⟩ := h'
  refine ⟨hij,?_,?_⟩
  · intro z hz
    obtain ⟨u,huz,hux⟩ := tx.descend ty hl hr hπ hσ hτ hc hqp hv hlink z
      (hl.2.2 _ _ _ hz ay.2.1)
    obtain ⟨v,hvu,hvx⟩ := ax.2.2.1 u hux
    exact ⟨v,hl.2.2 _ _ _ hvu huz,hvx⟩
  · intro l a hli hn hla
    have hpx := hp.2 _ _ tx.1
    have hpy := hp.2 _ _ (hc y' q p ty.1 hqp)
    obtain ⟨a',ha',_⟩ := hpx.1.entry hli
    obtain rfl := hx.single (ax.2.2.2 _ _ hn (ha'.mono hpx.2)) hla
    exact ay.2.2.2 _ _ hn (ha'.mono hpy.2)

theorem groundTailObservation.width (h : groundTailObservation L γ b R π p V y)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hrow : groundDecisionRow L b B W n)
    (hread : ∀ d s, graphAt V d s → ∃ z, belongs z H ∧ groundRowBelow L b B W n s z)
    (hd : groundPossibilities L y B W n D) {a : M} (hw : embeds H a) :
    embeds D a := by
  obtain ⟨_,hm,ha⟩ := h
  exact (embeds.subset (hm.row hπ hl hrow hread ha.1 ha.2.1 hd)).trans hw

variable {t τ' σ' π' Y X K κ C T W₀ I A E d m : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {Q₀ Z₀ U₀ J₀ ρ H₀ V₀ p₀ b₀ : hg.Extension ho.preorder}

theorem GroundTailFactor.restriction
    (j : GroundTailFactor hg ho τ U₀ J₀ Q₀ Z₀ ρ)
    (hτ : groundHistoryProjection τ S A i) :
    groundHistoryProjection ρ U₀ Q₀ (hg.embed ho i) := by
  refine ⟨j.projection.graph,?_⟩
  intro a c hac
  obtain ⟨a,c,hac',rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ((j.read _ _).mp hac).2
  obtain ⟨⟨D,hD⟩,hs⟩ := hτ.2 _ _ hac'
  exact ⟨⟨_,hg.embed_function ho hD⟩,(hg.embed_subset ho _ _).mpr hs⟩

variable [Countable M]

/-- The admissibility test for a single reading only requires the
old carrier envelope, not that the reading itself is old. -/
theorem groundSumIteration.observe_thread
    (h : groundSumIteration w K κ C T X Y m) (hs : groundIndexSystem w W₀ K κ I C)
    (hl : groundLayer T C w δ S L) (hi : groundLayer T C w i A E)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ) (hδ : ordinalSet δ)
    (hγδ : isSubset γ δ) (hio : ordinalSet i) (hid : isSubset i δ) (hδκ : isSubset δ κ)
    (hτ : groundHistoryProjection τ S A i)
    (hπ : groundHistoryProjection π A P γ) (hσ : groundHistoryProjection σ S P γ)
    (ki : GroundFactor hg ho π A E Q₀ Z₀) (k : GroundFactor hg ho σ S L U₀ J₀)
    (j : GroundTailFactor hg ho τ U₀ J₀ Q₀ Z₀ ρ)
    (hm : groundMasterSupply P R w) (hp : belongs p₀ Q₀)
    (hv : groundThread Q₀ Z₀ ρ H₀ V₀) (hpre : groundProjectedPredense Z₀ ρ H₀ p₀)
    (hH₀ : isSubset H₀ U₀) (hsmall : embeds H₀ (hg.embed ho w)) (hb : belongs b₀ U₀)
    (hread : ∀ d s, graphAt V₀ d s → graphAt J₀ s b₀) :
    ∃ y, groundTailObservation J₀ (hg.embed ho γ) b₀ Z₀ ρ p₀ V₀ y := by
  let _ := hg.zfc ho
  obtain ⟨x,hx⟩ := h.realize_thread hs hl hi hio hid hδκ hτ hπ hσ ki k j hm hp hv hpre hH₀ hsmall
  have hxU := (show functionOn ρ U₀ from ⟨Q₀,j.projection.graph⟩).domain hx.1
  obtain ⟨y,hy⟩ := h.adjust_tail hs hl hγl hγ hδ hγδ hδκ hσ k hb hxU
    (hx.below j.projection k.preorder hread)
  exact ⟨y,x,hx,hy⟩

end Michael.Internal
