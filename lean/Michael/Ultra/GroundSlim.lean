module

public import Michael.Ultra.GroundSpecNumbers

/-!
# Simultaneous thinning of the invariant

Combine one batch per finite specification. At its positive index k,
the batch has the prescribed colors at all coordinates whose inner
width is at most k. The union has the required outer width and solves
every original demand, so it can be adjoined as one cell.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {Ω w A C b c h v f g E k D o : M}

def groundSpecBatch (Ω w C b c v g E k D : M) : Prop :=
  isSubset D Ω ∧ groundColorBatch c D g v k ∧
    ∀ R N l P, groundSpecNumber E R N l P k → groundSpecSolved Ω w C R N l P b D

def groundSpecBatchF : Code 10 :=
  isSubsetF 9 0 ⊓ (groundColorBatchF 4 9 6 5 8 ⊓ allQ (allQ (allQ (allQ
    (impQ (groundSpecNumberF 7 10 11 12 13 8) (groundSpecSolvedF 0 1 2 10 11 12 13 3 9))))))

theorem realize_groundSpecBatch (Ω w C b c v g E k D : M) :
    groundSpecBatchF.Realize default (Fin.snoc (Fin.snoc ![Ω,w,C,b,c,v,g,E] k) D) ↔
      groundSpecBatch Ω w C b c v g E k D := by
  simp only [groundSpecBatchF,groundSpecBatch,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_isSubset,
    realize_groundColorBatch,realize_groundSpecNumber,realize_groundSpecSolved]
  rfl

variable [M ⊨ ZFC.theory]

theorem groundUltraUniform.spec_batch {X : M} (hu : groundUltraUniform Ω w C b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hh : functionGraph h w w)
    (hc : functionOn c Ω) (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (hv : functionGraph v w w) (hcell : groundColorCells w c v C)
    (hg : groundWidth w g) (hE : injectiveGraph E X w) (hk : belongs k w) :
    ∃ D, groundSpecBatch Ω w C b c v g E k D := by
  by_cases h : ∃ R N l P q G, groundSpecNumber E R N l P k ∧
      groundUltraDemand w C R N l q G ∧ groundRequestWords l G P
  · obtain ⟨R,N,l,P,q,G,hn,hd,hp⟩ := h
    have hne : ¬isEmptySet k := by
      obtain ⟨_,_,_,i,_,_,_,_,hi⟩ := hn
      exact fun he => he i ((hi i).mpr (.inr rfl))
    obtain ⟨D,hD,hbatch,hsol⟩ := hu.thin_spec hw hΩ hh hc hvec hv hcell hg hk hne hd hp
    refine ⟨D,hD,hbatch,?_⟩
    intro R' N' l' P' hn'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hn.unique hw hE hn'
    exact hsol
  obtain ⟨o,_,ho⟩ := hw.1.1
  exact ⟨o,fun e he => (ho e he).elim,groundColorBatch.empty ho hg c v k,
    fun R N l P hn q G hd hp => (h ⟨R,N,l,P,q,G,hn,hd,hp⟩).elim⟩

theorem groundUltraUniform.slim (hu : groundUltraUniform Ω w C b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hcnt : embeds C w)
    (hh : functionGraph h w w) (hc : functionOn c Ω)
    (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (hv : functionGraph v w w) (hcell : groundColorCells w c v C)
    (hf : groundWidth w f) :
    ∃ D, isSubset D Ω ∧ groundColorNarrow c D f v ∧
      ∀ R N l q G, groundUltraDemand w C R N l q G →
        ∃ e, belongs e D ∧ groundUltraSolved Ω w b R N l q G e := by
  obtain ⟨X,E,hE,hnums⟩ := ground_spec_numbers hw hcnt
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  obtain ⟨F,hF,hF'⟩ := ground_uniformize w groundSpecBatchF ![Ω,w,C,b,c,v,g,E] (by
    intro k hk
    simp only [realize_groundSpecBatch]
    exact hu.spec_batch hw hΩ hh hc hvec hv hcell hg hE hk)
  simp only [realize_groundSpecBatch] at hF'
  obtain ⟨D,hD⟩ := hF.union_range
  refine ⟨D,?_,groundColorBatch.merge hw hf hg hsq hF
    (fun k A h => (hF' k A h).2.1) (fun x => (hD x).mp),?_⟩
  · intro e he
    obtain ⟨k,A,hk,he⟩ := (hD e).mp he
    exact (hF' k A hk).1 e he
  · intro R N l q G hd
    obtain ⟨P,k,hp,hk,hn⟩ := hnums R N l q G hd
    obtain ⟨A,hA,_⟩ := hF.entry hk
    obtain ⟨e,he,hsol⟩ := (hF' k A hA).2.2 R N l P hn q G hd hp
    exact ⟨e,(hD e).mpr ⟨k,A,hA,he⟩,hsol⟩

/-- Lemma 8.4 for the internal invariant in an arbitrary ZFC model. -/
theorem groundUltraInvariant.slim (ha : groundUltraInvariant Ω w A)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hcnt : embeds A w)
    (hh : functionGraph h w w) (hc : functionOn c Ω)
    (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (hf : groundWidth w f) (ho : isEmptySet o) :
    ∃ B D v r, isSubset D Ω ∧ groundColorVector w h v ∧ groundColorNarrow c D f v ∧
      pairCode r D o ∧ (∀ x, belongs x B ↔ belongs x A ∨ x = r) ∧
      embeds B w ∧ groundUltraInvariant Ω w B := by
  obtain ⟨C,v,hac,hcw,hi,hv,hcell⟩ := ha.add_cells hw hΩ hcnt hh hc hvec
  obtain ⟨b,hb,hu⟩ := hi.uniform hw hΩ hcw
  obtain ⟨D,hd,hthin,hsol⟩ := hu.slim hw hΩ hcw hh hc hvec hv.1 hcell hf
  obtain ⟨r,hr⟩ := pairCode_exists D o
  have hadd : groundUltraAdmits Ω w A r b := by
    intro R N l q G h
    obtain ⟨e,he,hs⟩ := hsol R N l q G ⟨h.1,fun x hx => hac x (h.2.1 x hx),h.2.2⟩
    exact ⟨e,hs,(groundUltraAccept.cell hw ho hr).mpr he⟩
  obtain ⟨Y,hY⟩ := doubleton_exists r r
  obtain ⟨B,hB⟩ := ground_union₂ A Y
  have h' (x : M) := (hB x).trans (or_congr Iff.rfl (singleton_iff.mpr hY x))
  exact ⟨B,D,v,r,hd,hv,hthin,hr,h',hw.indexSize.adjoin hcnt (fun _ => (h' _).mp),
    (hadd.adjoin h').invariant hb⟩

end Michael.Internal
