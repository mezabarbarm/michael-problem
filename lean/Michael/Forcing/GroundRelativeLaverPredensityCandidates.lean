module

public import Michael.Forcing.GroundRelativeLaverPredensityFamily

/-!
# The candidate for a single cutoff inside a prefix extension

The two projections are from the full forcing to the next prefix (σ),
and from that prefix to the current one (τ). The stronger t lives in
the second quotient; it is not identified with the projection of s.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


def groundWordCandidate (w L b B W σ Z τ J D U d x v l s t C : M) : Prop :=
  belongs s D ∧ graphAt L s x ∧ groundWordBlock L b B W l s v ∧
    (∃ u, graphAt σ s u ∧ graphAt Z t u) ∧
    (∃ a, graphAt τ t a ∧ belongs a U) ∧ groundSlalom w d C ∧
    ∃ T, graphAt J s T ∧ ∀ i, belongs i w → ∀ E, graphAt C i E →
      groundProjectedRow τ Z B T U t i E

def groundWordCandidateF {n : ℕ} (w L b B W σ Z τ J D U d x v l s t C : Fin n) : Code n :=
  groundReindex (belongsF 15 9 ⊓ (graphAtF 1 15 12 ⊓ (groundWordBlockF 1 2 3 4 14 15 13 ⊓
    (exQ (graphAtF 5 15 18 ⊓ graphAtF 6 16 18) ⊓
    (exQ (graphAtF 7 16 18 ⊓ belongsF 18 10) ⊓ (groundSlalomF 0 11 17 ⊓
    exQ (graphAtF 8 15 18 ⊓ allQ (impQ (belongsF 19 0) (allQ (impQ (graphAtF 17 19 20)
      (groundProjectedRowF 7 6 3 18 10 16 19 20)))))))))))
    ![w,L,b,B,W,σ,Z,τ,J,D,U,d,x,v,l,s,t,C]

theorem realize_groundWordCandidate {n : ℕ} (w L b B W σ Z τ J D U d x v l s t C : Fin n)
    (a : Empty → M) (z : Fin n → M) :
    (groundWordCandidateF w L b B W σ Z τ J D U d x v l s t C).Realize a z ↔
      groundWordCandidate (z w) (z L) (z b) (z B) (z W) (z σ) (z Z) (z τ)
        (z J) (z D) (z U) (z d) (z x) (z v) (z l) (z s) (z t) (z C) := by
  simp only [groundWordCandidateF,groundWordCandidate,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundWordBlock,
    realize_groundSlalom,realize_groundProjectedRow]
  rfl

variable {c e d x l σ τ J D X F : M} {G : Set M} {hg : GroundGeneric P R G}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}
variable {S' L' Q' Z' : hg.Extension ho.preorder}

theorem groundWordTables.candidate (h : groundWordTables hz σ S L w b B W X F J)
    (f : GroundFactor hg ho π S L S' L') (g : GroundFactor hg ho τ Q Z Q' Z')
    (hσ : GroundProjection σ S L Q Z)
    (hc : ∀ x u a, graphAt σ x u → graphAt π x a → graphAt τ u a)
    (hl : groundLaver Q' Z' (hg.embed ho w)) (hd : groundWidth w d)
    (hD : groundDense S L D) (hxb : graphAt L x b) (hlw : belongs l w)
    {v : hg.Extension ho.preorder}
    (hv : groundRowWord (hg.embed ho w) L' (hg.embed ho b) (hg.embed ho B)
      (hg.embed ho W) (hg.embed ho x) v)
    {K : GroundName P} (hK : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder K) ↔ a ∈ G) :
    ∃ s t C, groundWordCandidate (hg.embed ho w) (hg.embed ho L) (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho σ) (hg.embed ho Z) (hg.embed ho τ)
      (hg.embed ho J) (hg.embed ho D) (hg.interpret ho.preorder K) (hg.embed ho d)
      (hg.embed ho x) v (hg.embed ho l) s t C := by
  obtain ⟨s,a,hsD,hsx,hsa,hag,hseg⟩ := f.word_block hv hD hlw
  obtain ⟨u,_,hsu,_⟩ := hσ.graph.2 s (hD.1 _ hsD)
  have hu := g.active.mpr ⟨a,hag,hc _ _ _ hsu hsa⟩
  have hsb := f.order.2.2 _ _ _ hsx hxb
  obtain ⟨T,hsT,_⟩ := h.tables.entry ((h.dom s).mpr hsb)
  obtain ⟨ht,hfin⟩ := h.finite s u T hsu hsT
  obtain ⟨t,r,htu,htr,hrg,C,hC,hcov⟩ :=
    g.local_slalom hu ht (hfin.active hg ho τ) (hg.embed_width ho hd) hl
  refine ⟨_,_,C,(hg.embed_mem ho _ _).mpr hsD,(hg.embed_graph ho _ _ _).mpr hsx,hseg,
    ⟨_,(hg.embed_graph ho _ _ _).mpr hsu,(hg.embed_graph ho _ _ _).mpr htu⟩,
    ⟨_,(hg.embed_graph ho _ _ _).mpr htr,(hK r).mpr hrg⟩,hC,
    _,(hg.embed_graph ho _ _ _).mpr hsT,?_⟩
  intro i hi E hE
  obtain ⟨i,hi₀,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
  exact (hg.projected_row_iff ho hK τ Z B T t i E).mpr
    (fun z a y hza ha hzy => hcov i hi₀ z a y hza ha hzy E hE)

end Michael.Internal
