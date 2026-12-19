module

public import Michael.Forcing.GroundRelativeLaverPredensityFits

/-!
# Splicing an interpretation with a captured tail

The old word is known to fit H. The new word is only estimated from
the cutoff onwards, and only on the relevant finite alphabet. This
suffices to protect the entire new word above a single old prefix tag.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {τ σ c e x d t H X J D F l n E : M} {G : Set M} {hg : GroundGeneric P R G}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}
variable {v C : hg.Extension ho.preorder} {K : GroundName P}

theorem groundWordTables.splice [Countable M] (family : groundWordTables hz σ S L w b B W X F J)
    (hσ : GroundProjection σ S L Q Z) (hl : preorderOn S L)
    (ht : groundDecisionTable L b w B W) (hw : omegaSet w)
    (hE : functionOn E w) (he : ∀ i V, graphAt E i V → groundPossibilities L b B W i V)
    (hv : functionGraph v (hg.embed ho w) (hg.embed ho B))
    (hV : ∀ i, belongs i w → ∀ A, graphAt H i A → ∀ y,
      graphAt v (hg.embed ho i) y → belongs y (hg.embed ho A))
    (hK : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder K) ↔ a ∈ G)
    (hc : groundWordCandidate (hg.embed ho w) (hg.embed ho L) (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho σ) (hg.embed ho Z) (hg.embed ho τ)
      (hg.embed ho J) (hg.embed ho D) (hg.interpret ho.preorder K) (hg.embed ho d)
      (hg.embed ho x) v (hg.embed ho l) (hg.embed ho s) (hg.embed ho t) C)
    (htail : ∀ i, belongs i w → ¬ belongs i l → ∀ V Z' A,
      graphAt E i V → graphAt C (hg.embed ho i) Z' → graphAt H i A →
      ∀ y, belongs y (hg.embed ho V) → belongs y Z' → belongs y (hg.embed ho A)) :
    belongs s D ∧ graphAt L s x ∧ (∃ u, graphAt σ s u ∧ graphAt Z t u) ∧
      (∀ i, belongs i w → belongs i l → ∀ A, graphAt H i A →
        ∃ y, belongs y A ∧ groundRowBelow L b B W i s y) ∧
      ∃ a r T, a ∈ G ∧ graphAt τ t r ∧ graphAt R a r ∧ graphAt J s T ∧
        groundWordCover w B R Z T H τ t a := by
  let _ := hg.zfc ho
  obtain ⟨hsD,hsx,hblock,⟨u,hsu,htu⟩,⟨r,htr,hr⟩,hC,T,hsT,hcov⟩ := hc
  obtain ⟨s',u,hsu',es,rfl⟩ := (hg.graph_embed_iff ho σ _ _).mp hsu
  obtain rfl := hg.embed_injective ho es
  obtain ⟨t',r,htr',et,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp htr
  obtain rfl := hg.embed_injective ho et
  obtain ⟨s',T,hsT',es,rfl⟩ := (hg.graph_embed_iff ho J _ _).mp hsT
  obtain rfl := hg.embed_injective ho es
  have htu' := (hg.embed_graph ho Z _ _).mp htu
  have hleft : ∀ i, belongs i w → belongs i l → ∀ A, graphAt H i A →
      ∃ y, belongs y A ∧ groundRowBelow L b B W i s y := by
    intro i hi hil A hA
    obtain ⟨y,hy,hiy,_⟩ := hv.2 _ ((hg.embed_mem ho i w).mpr hi)
    obtain ⟨z,_,rfl⟩ := (hg.belongs_embed_iff ho y B).mp hy
    exact ⟨z,(hg.embed_mem ho z A).mp (hV _ hi _ hA _ hiy),
      (hg.row_below_iff ho).mp (hblock _ _ ((hg.embed_mem ho _ _).mpr hil) hiy)⟩
  refine ⟨(hg.embed_mem ho _ _).mp hsD,(hg.embed_graph ho _ _ _).mp hsx,
    ⟨u,hsu',htu'⟩,hleft,?_⟩
  obtain ⟨z,hz',_⟩ := family.graph.entry (family.tables.domain hsT')
  let N : GroundName Q := ⟨z,family.name _ _ hz'⟩
  have hrG := (hK _).mp hr
  have hgood : ∀ i, belongs i w → ∀ A, graphAt H i A → ∀ q a y,
      graphAt τ q a → a ∈ G → groundDecision Z t B T i q y → belongs y A := by
    intro i hi A hA q a y hqa ha hdec
    have hq := (hz.preorder.2.1 _ _ hdec.1).1
    have hdec' := (family.exactAt s N hz' T hsT' q hq i hi y hdec.2.1).mp hdec.2.2
    obtain ⟨u',_,hus,_,_,huy⟩ := family.1.reflect
      (N := N) hσ hl hw hsu' hz' hi (hz.preorder.2.2 _ _ _ hdec.1 htu') hdec'
    by_cases hil : belongs i l
    · obtain ⟨y',hy',hrow⟩ := hleft i hi hil A hA
      have h := hrow.compatible hl (ht _ hi) huy ⟨u',hl.1 _ (hl.2.1 _ _ hus).1,hus⟩
      exact h.symm ▸ hy'
    · obtain ⟨V,hIV,_⟩ := hE.entry hi
      obtain ⟨Z',hZ',_⟩ := hC.1.entry ((hg.embed_mem ho _ _).mpr hi)
      have hyV := (he i V hIV y).mpr ⟨u',huy⟩
      have hyZ := (hg.projected_row_iff ho hK τ Z B T t i Z').mp
        (hcov _ ((hg.embed_mem ho _ _).mpr hi) _ hZ') q a y hqa ha hdec
      exact (hg.embed_mem ho y A).mp
        (htail i hi hil V Z' A hIV hZ' hA _ ((hg.embed_mem ho y V).mpr hyV) hyZ)
  obtain ⟨a,ha,har,hcover⟩ := hg.localize_word ho.preorder hrG hgood
  exact ⟨a,r,T,ha,htr',har,hsT',hcover⟩

end Michael.Internal
