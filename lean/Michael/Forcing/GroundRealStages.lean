module

public import Michael.Forcing.GroundStageValues

/-! # One internal sequence of the real sets of all prefixes -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundStageReads (A X H w i E : M) : Prop :=
  ∃ Y, graphAt A i Y ∧ groundReadReals X H Y w E

def groundStageReadsF (A X H w i E : Fin n) : Code n :=
  exQ (graphAtF A.castSucc i.castSucc (Fin.last n) ⊓
    groundReadRealsF X.castSucc H.castSucc (Fin.last n) w.castSucc E.castSucc)

theorem realize_groundStageReads (A X H w i E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageReadsF A X H w i E).Realize e v ↔
      groundStageReads (v A) (v X) (v H) (v w) (v i) (v E) := by
  simp only [groundStageReadsF,groundStageReads,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundReadReals,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {A X H w κ : M}

theorem functionOn.read_stages (hA : functionOn A κ) (X H w : M) :
    ∃ S, functionOn S κ ∧ ∀ i E, graphAt S i E → groundStageReads A X H w i E := by
  obtain ⟨B,S,hS,he⟩ := ground_function κ (groundStageReadsF 0 1 2 3 4 5)
    ![A,X,H,w] (by
      intro i hi
      simp only [realize_groundStageReads]
      obtain ⟨Y,hiY,_⟩ := hA.entry hi
      obtain ⟨E,hE,_⟩ := groundReadReals.existsUnique X H Y w
      refine ⟨E,⟨Y,hiY,hE⟩,?_⟩
      rintro E' ⟨Y',hiY',hE'⟩
      obtain rfl := hA.single hiY hiY'
      exact hE'.unique hE)
  simp only [realize_groundStageReads] at he
  have hon : functionOn S κ := ⟨B,hS.1⟩
  exact ⟨S,hon,fun i E hiE => (he i (hon.domain hiE) E).mp hiE⟩

variable {P R t W K I C T L : M} {G : Set M}

theorem groundLabeled.real_stages (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : forcingOrder P R t) (hp : groundProper P R w) (hg : GroundGeneric P R G)
    {B : hg.Extension ho.preorder} (hB : baireSpace B (hg.embed ho w)) :
    ∃ S : hg.Extension ho.preorder, functionOn S (hg.embed ho κ) ∧
      ∀ i E, graphAt S (hg.embed ho i) E →
        isSubset E B ∧ embeds E (hg.embed ho K) ∧
        ∀ Q Z b F, (hf : groundPrefixStage P R T C w i Q Z b F) →
          ∀ f, belongs f E ↔
            ∃ z : (hg.project ho.preorder hf.proj).Extension hf.order.preorder,
              GroundRealTrace hg ho (hg.project ho.preorder hf.proj) hf.order w f z := by
  let _ := hg.zfc ho
  obtain ⟨D,hD,hDw⟩ := h.omega.indexSize.2
  obtain ⟨A,hA,hAe⟩ := hl.stage_families h ht hh hr ho.preorder hp hDw
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  obtain ⟨Z,hAf⟩ := hA
  have ha : functionOn (hg.embed ho A) (hg.embed ho κ) := ⟨_,hg.embed_function ho hAf⟩
  obtain ⟨S,hS,hSe⟩ := ha.read_stages (hg.embed ho D) J (hg.embed ho w)
  refine ⟨S,hS,?_⟩
  intro i E hiE
  obtain ⟨Y,hiY,hEY⟩ := hSe _ E hiE
  obtain ⟨i0,Y0,hiY0,hei,rfl⟩ := (hg.graph_embed_iff ho A _ Y).mp hiY
  have hii : i0 = i := hg.embed_injective ho hei.symm
  subst i0
  obtain ⟨hY,hYK⟩ := hAe i Y0 hiY0
  refine ⟨fun f hf => (hB f).mpr ((hEY f).mp hf).1,
    hEY.embeds.trans (hg.embed_embeds ho hYK),?_⟩
  intro Q Z b F hf f
  exact hEY.prefix_iff hf hh ho hg hD hY hJ f

end Michael.Internal
