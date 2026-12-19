module

public import Michael.Model.GroundTailFactorFusion
public import Michael.Model.GroundTailFactorProgram

/-!
# Repairing the base of a mixed history

Although the quotient need not be separative, a separative comparison
can be made literal by changing only the part in the original generic.
This avoids requiring the original decision table to contain labels
on conditions outside its specified cone.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {L γ δ b x y : M}

def groundTailAdjustment (L γ b x y : M) : Prop :=
  graphAt L y b ∧ graphAt L y x ∧
    (∀ z, graphAt L z x → groundCompatible L z y) ∧
    ∀ j a, ¬belongs j γ → graphAt x j a → graphAt y j a

def groundTailAdjustmentF {n : ℕ} (L γ b x y : Fin n) : Code n := groundReindex
  (graphAtF 0 4 2 ⊓ (graphAtF 0 4 3 ⊓
    (allQ (impQ (graphAtF 0 5 3) (groundCompatibleF 0 5 4)) ⊓
      allQ (allQ (impQ (notQ (belongsF 5 1)) (impQ (graphAtF 3 5 6) (graphAtF 4 5 6)))))))
  ![L,γ,b,x,y]

omit [M ⊨ ZFC.theory] in
theorem realize_groundTailAdjustment {n : ℕ} (L γ b x y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTailAdjustmentF L γ b x y).Realize e v ↔
      groundTailAdjustment (v L) (v γ) (v b) (v x) (v y) := by
  simp only [groundTailAdjustmentF,groundTailAdjustment,realize_groundReindex,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundCompatible,realize_belongs]
  rfl

variable {P R t S π C T K κ I w W X Y m : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {Q Z p q : hg.Extension ho.preorder}

theorem GroundFactor.on_cone (k : GroundFactor hg ho π S L Q Z)
    (hs : separativeOn S L) (hy : belongs y S)
    (he : ∀ z, graphAt Z z (hg.embed ho x) → groundCompatible Z z (hg.embed ho y)) :
    ∃ v ∈ G, ∀ a u, graphAt π a u → graphAt R u v → graphAt L a x → graphAt L a y := by
  obtain ⟨D,hd⟩ := ground_separate P
    (exQ (graphAtF 0 5 4 ⊓ (graphAtF 1 5 2 ⊓ notQ (groundCompatibleF 1 5 3)))) ![π,L,x,y]
  simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_not,
    realize_graphAt,realize_groundCompatible] at hd
  change ∀ u, belongs u D ↔ belongs u P ∧ ∃ a, graphAt π a u ∧ graphAt L a x ∧
    ¬groundCompatible L a y at hd
  rcases hg.meet_or_avoid ho.preorder D with ⟨u,hu,hud⟩|⟨v,hv,havoid⟩
  · obtain ⟨_,a,hau,hax,hbad⟩ := (hd _).mp hud
    obtain ⟨w,hwa,hwy⟩ := he _ (k.up (k.active.mpr ⟨u,hu,hau⟩) hax)
    obtain ⟨w,_,_,_,rfl⟩ := (k.carrier _).mp (k.preorder.2.1 _ _ hwa).1
    exact (hbad ⟨w,k.down hwa,k.down hwy⟩).elim
  · refine ⟨v,hv,?_⟩
    intro a u hau huv hax
    by_contra hn
    obtain ⟨l,hl,hla,hno⟩ := hs a y (k.order.2.1 _ _ hax).1 hy hn
    obtain ⟨d,hdP,hld,_⟩ := k.projection.graph.2 l hl
    refine havoid d (ho.2.2.1 _ _ _ (k.projection.mono hld hau hla) huv)
      ((hd _).mpr ⟨hdP,l,hld,k.order.2.2 _ _ _ hla hax,?_⟩)
    rintro ⟨r,hrl,hry⟩
    exact hno r (k.order.2.1 _ _ hrl).1 hrl hry

variable [Countable M]

/-- No tail letter changes. In particular this normalization can be
applied independently to successive conditions of a fusion. -/
theorem groundSumIteration.adjust_tail
    (h : groundSumIteration w K κ C T X Y m) (hs : groundIndexSystem w W K κ I C)
    (hl : groundLayer T C w δ S L) (hγl : groundLayer T C w γ P R)
    (hγ : ordinalSet γ) (hδ : ordinalSet δ) (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hπ : groundHistoryProjection π S P γ) (k : GroundFactor hg ho π S L Q Z)
    (hp : belongs p Q) (hq : belongs q Q)
    (he : ∀ z, graphAt Z z q → groundCompatible Z z p) :
    ∃ q', groundTailAdjustment Z (hg.embed ho γ) p q q' := by
  let _ := hg.zfc ho
  obtain ⟨x,a,hxa,ha,rfl⟩ := (k.carrier _).mp hq
  obtain ⟨y,c,hyc,_,rfl⟩ := (k.carrier _).mp hp
  have hx := k.history_of_member hl hq
  have hy := (show functionOn π S from ⟨P,hπ.1⟩).domain hyc
  obtain ⟨v,hv,hcone⟩ := k.on_cone (h.separative hs hδκ hδ.1 hl.1 hl.2) hy he
  obtain ⟨u,hu,hua,huv⟩ := hg.directed ha hv
  obtain ⟨r,⟨hr,hist,hur⟩,_⟩ := hx.replace ((hγl.1 _).mp (hg.domain hu)) hs.omega hγδ
  have hrS := (hl.1 _).mpr hist
  have hru := (hπ.at_iff hl.1 hrS _).mpr hur
  have hrQ := k.active.mpr ⟨u,hu,hru⟩
  have hrx := (hl.2.at_iff _ _).mpr ⟨hrS,(hl.1 _).mpr hx,h.1.lift hδκ hγδ hγ.1 hx
    (hπ.2 _ _ hxa) hr hist ((hγl.2.at_iff _ _).mp hua).2.2⟩
  refine ⟨_,k.up hrQ (hcone r u hru huv hrx),k.up hrQ hrx,?_,?_⟩
  · apply k.below_of_tail hγl hl hπ hγ hs.second.cardinal.1 hδκ h.1 hs.alphabet.1 hrQ hu
    intro z _ j l a' d hj hl' ha' hd _
    obtain rfl := hx.1.1.single ((hr.outside (hist.1.1.domain hl') hj l).mp hl') ha'
    obtain ⟨U,hU,hlU⟩ := hist.1.2 _ _ hl'
    obtain ⟨t,ht,_⟩ := h.1.1.entry (hδκ _ (hist.1.1.domain hl'))
    exact ⟨t,ht,(h.1.2 _ _ ht d hd U hU l hlU).1⟩
  · intro j a' hj ha'
    obtain ⟨j,z,hjz,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp ha'
    exact (hg.embed_graph ho _ _ _).mpr ((hr.outside (hx.1.1.domain hjz)
      (fun h => hj ((hg.embed_mem ho _ _).mpr h)) z).mpr hjz)

end Michael.Internal
