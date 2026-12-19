module

public import Michael.Model.GroundMichaelAssemblyOrbit
public import Michael.Model.GroundSumLocalHullClock

/-! # States with a local decision relation

A local state contains only the current cut, prefix and decision
relation. Membership in the hull is checked on the current cone;
the selected relation need not belong to the hull. The coding of a
move is exactly the original one. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w κ K U γ S L i j p q V Z A D B x y : M}

def groundLocalMasterState (T C w U γ S L x : M) : Prop :=
  ∃ i p V, groundMasterTriple x i p V ∧ belongs i γ ∧ belongs i U ∧
    groundLaverLocalStage T C w U S L i p V

def groundLocalMasterStateF (T C w U γ S L x : Fin n) : Code n := groundReindex
  (exQ (exQ (exQ (groundMasterTripleF 7 8 9 10 ⊓ (belongsF 8 4 ⊓ (belongsF 8 3 ⊓
     exQ (exQ (exQ (exQ (
      groundLayerF 0 1 2 8 11 12 ⊓ (groundHistoryProjectionF 13 5 11 8 ⊓
      (belongsF 9 11 ⊓ (groundMasterOnF 11 12 3 9 ⊓ (isSubsetF 14 5 ⊓
      (groundProjectedPredenseF 12 13 14 9 ⊓ (groundThreadF 11 12 13 14 10 ⊓
      allQ (allQ (impQ (graphAtF 12 15 9) (impQ (graphAtF 10 15 16)
        (belongsF 16 3))))))))))))))))))))
  ![T,C,w,U,γ,S,L,x]

theorem realize_groundLocalMasterState (T C w U γ S L x : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalMasterStateF T C w U γ S L x).Realize e v ↔
      groundLocalMasterState (v T) (v C) (v w) (v U) (v γ) (v S) (v L) (v x) := by
  simp only [groundLocalMasterStateF,realize_groundReindex,groundLocalMasterState,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundMasterTriple,
    realize_belongs,realize_groundLayer,realize_groundHistoryProjection,realize_groundMasterOn,
    realize_isSubset,realize_groundProjectedPredense,realize_groundThread,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt]
  constructor
  · rintro ⟨i,p,V,hx,hi,hu,hw⟩
    exact ⟨i,p,V,hx,hi,hu,⟨hw⟩⟩
  · rintro ⟨i,p,V,hx,hi,hu,hs⟩
    exact ⟨i,p,V,hx,hi,hu,hs.witness⟩

variable [M ⊨ ZFC.theory]

theorem groundLocalMasterState.unpack (h : groundLocalMasterState T C w U γ S L x)
    (ht : groundMasterTriple x i p V) :
    belongs i γ ∧ belongs i U ∧ groundLaverLocalStage T C w U S L i p V := by
  obtain ⟨j,q,Z,ht',hs⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := ht.unique ht'
  exact hs

theorem groundMasterSystem.localStateSpace (hm : groundMasterSystem T C w κ K U)
    (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L) :
    ∃ X, ∀ x, belongs x X ↔ groundLocalMasterState T C w U γ S L x := by
  obtain ⟨D,V,A,ha⟩ := ground_history_parameters hm.alphabet hm.ordinal w
  obtain ⟨B,hb,_⟩ := ground_product A A
  obtain ⟨E,he,_⟩ := ground_product A B
  obtain ⟨X,hX⟩ := ground_separate E (groundLocalMasterStateF 0 1 2 3 4 5 6 7) ![T,C,w,U,γ,S,L]
  simp only [realize_groundLocalMasterState] at hX
  change ∀ x, belongs x X ↔ belongs x E ∧ groundLocalMasterState T C w U γ S L x at hX
  refine ⟨X,fun x => (hX x).trans ⟨fun e => e.2,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨i,p,z,⟨a,hx,haz⟩,hi,_,hs⟩ := e
  obtain ⟨P,R,π,W,hP,_,hp,_,hW,_,ht⟩ := hs.witness
  have hiD := (ha.cuts i).mpr (.inl (hγκ _ hi))
  have hiP := ha.stage hiD hP.1
  have hSP := ha.stage ((ha.cut_iff hm.ordinal hγ).mpr hγκ) hS.1
  refine (he x).mpr ⟨i,ha.cut _ hiD,a,(hb a).mpr
    ⟨p,ha.point _ (hiP _ hp),z,ha.relations z ?_,haz⟩,hx⟩
  intro b hb'
  obtain ⟨c,hc,d,hd,hb''⟩ := ht.1.1 b hb'
  exact ⟨c,hiP _ hc,d,hSP _ (hW _ hd),hb''⟩

end Michael.Internal

