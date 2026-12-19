module

public import Michael.Forcing.GroundRelativeLaverPredensityCandidates

/-!
# Localizing simultaneous coverage above a prefix tag

The list H can be external to the hull, though it must belong to the
ground model. Hence the new tag c may be outside the hull. Strengthening
the selected t to have projection c could lose t's hull membership;
we keep the two pieces of information separate.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {τ σ c e x d t T H J D F : M} {G : Set M} {hz : forcingOrder Q Z e}

def groundWordMiss (w B Z T H τ t a : M) : Prop :=
  ∃ i K r y, belongs i w ∧ graphAt H i K ∧ graphAt τ r a ∧
    groundDecision Z t B T i r y ∧ ¬ belongs y K

def groundWordMissF {n : ℕ} (w B Z T H τ t a : Fin n) : Code n :=
  groundReindex (exQ (exQ (exQ (exQ (belongsF 8 0 ⊓ (graphAtF 4 8 9 ⊓
    (graphAtF 5 10 7 ⊓ (groundDecisionF 2 6 1 3 8 10 11 ⊓ notQ (belongsF 11 9)))))))))
    ![w,B,Z,T,H,τ,t,a]

theorem realize_groundWordMiss {n : ℕ} (w B Z T H τ t a : Fin n)
    (v : Empty → M) (z : Fin n → M) :
    (groundWordMissF w B Z T H τ t a).Realize v z ↔
      groundWordMiss (z w) (z B) (z Z) (z T) (z H) (z τ) (z t) (z a) := by
  simp only [groundWordMissF,groundWordMiss,realize_groundReindex,notQ,exQ,
    BoundedFormula.realize_not,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_groundDecision]
  rfl

def groundWordCover (w B R Z T H τ t c : M) : Prop :=
  ∀ a, graphAt R a c → ¬ groundWordMiss w B Z T H τ t a

def groundWordCoverF {n : ℕ} (w B R Z T H τ t c : Fin n) : Code n :=
  groundReindex (allQ (impQ (graphAtF 2 9 8) (notQ (groundWordMissF 0 1 3 4 5 6 7 9))))
    ![w,B,R,Z,T,H,τ,t,c]

theorem realize_groundWordCover {n : ℕ} (w B R Z T H τ t c : Fin n)
    (v : Empty → M) (z : Fin n → M) :
    (groundWordCoverF w B R Z T H τ t c).Realize v z ↔
      groundWordCover (z w) (z B) (z R) (z Z) (z T) (z H) (z τ) (z t) (z c) := by
  simp only [groundWordCoverF,groundWordCover,realize_groundReindex,notQ,impQ,allQ,
    BoundedFormula.realize_not,BoundedFormula.realize_imp,BoundedFormula.realize_all,
    realize_graphAt,realize_groundWordMiss]
  rfl

theorem GroundGeneric.localize_word (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hd : d ∈ G)
    (h : ∀ i, belongs i w → ∀ K, graphAt H i K → ∀ r a y, graphAt τ r a → a ∈ G →
      groundDecision Z t B T i r y → belongs y K) :
    ∃ c ∈ G, graphAt R c d ∧ groundWordCover w B R Z T H τ t c := by
  obtain ⟨E,hE⟩ := ground_separate P (groundWordMissF 0 1 2 3 4 5 6 7) ![w,B,Z,T,H,τ,t]
  simp only [realize_groundWordMiss] at hE
  have he : ∀ a, belongs a E ↔ belongs a P ∧ groundWordMiss w B Z T H τ t a := hE
  rcases hg.meet_or_avoid ho E with ⟨a,ha,h'⟩ | ⟨u,hu,h'⟩
  · obtain ⟨_,i,K,r,y,hi,hK,hra,hr,hy⟩ := (he a).mp h'
    exact (hy (h i hi K hK r a y hra ha hr)).elim
  · obtain ⟨c,hc,hcd,hcu⟩ := hg.directed hd hu
    exact ⟨c,hc,hcd,fun a hac hmiss => h' a (ho.2.2 _ _ _ hac hcu)
      ((he a).mpr ⟨(ho.2.1 _ _ hac).1,hmiss⟩)⟩

theorem groundWordCover.safe (h : groundWordCover w B R Z T H τ t c)
    (hτ : GroundProjection τ Q Z P R)
    (family : groundWordTables hz σ S L w b B W D F J)
    (hxT : graphAt J x T) {N : GroundName Q} (hxN : graphAt F x N.val)
    (hg : GroundGeneric Q Z G) (ht : t ∈ G)
    (hc : ∃ u ∈ G, graphAt τ u c) :
    ∀ i, belongs i w → ∀ K, graphAt H i K → ∀ y, belongs y B →
      graphAt (hg.interpret hz.preorder N) (hg.embed hz i) (hg.embed hz y) → belongs y K := by
  intro i hi K hK y hy hiy
  obtain ⟨u,hu,huc⟩ := hc
  obtain ⟨p,hp,hval⟩ := (hg.value_iff hz N i y).mp hiy
  obtain ⟨v,hv,hvt,hvu⟩ := hg.directed ht hu
  obtain ⟨r,hr,hrv,hrp⟩ := hg.directed hv hp
  obtain ⟨a,_,hra,_⟩ := hτ.graph.2 r (hg.domain hr)
  have hrc := hτ.mono hra huc (hz.preorder.2.2 _ _ _ hrv hvu)
  have hval' : hz.decidesValue r N i y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![N.val,(hz.check i).val,(hz.check y).val]) hval hz.preorder hrp
  have hd : groundDecision Z t B T i r y :=
    ⟨hz.preorder.2.2 _ _ _ hrv hvt,hy,
      (family.exactAt x N hxN T hxT r (hg.domain hr) i hi y hy).mpr hval'⟩
  exact Classical.byContradiction
    (fun hn => h a hrc ⟨i,K,r,y,hi,hK,hra,hd,hn⟩)

end Michael.Internal
