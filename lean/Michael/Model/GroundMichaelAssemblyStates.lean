module

public import Michael.Model.GroundMichaelAssemblyClock

/-! # Internal states for properness

A state is a triple (cut, prefix, thread). The current state's witness
to predensity is not remembered, so the state space is bounded by three
copies of the common parameter set. The test at n is one member of U:
if it is a dense set it is met, and if it is an ordinal below γ it is
passed. The comparison link is a formula of the ground.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w κ K U γ S L i j p q V Z A D B x y : M}

def groundMasterTriple (x i p V : M) : Prop :=
  ∃ a, pairCode x i a ∧ pairCode a p V

def groundMasterTripleF (x i p V : Fin n) : Code n :=
  groundReindex (exQ (pairCodeF 0 1 4 ⊓ pairCodeF 4 2 3)) ![x,i,p,V]

theorem realize_groundMasterTriple (x i p V : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMasterTripleF x i p V).Realize e v ↔ groundMasterTriple (v x) (v i) (v p) (v V) := by
  simp only [groundMasterTripleF,realize_groundReindex,groundMasterTriple,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode]
  rfl

def groundMasterState (T C w U γ S L x : M) : Prop :=
  ∃ i p V, groundMasterTriple x i p V ∧ belongs i γ ∧ belongs i U ∧
    groundLaverLimitStage T C w U S L i p V

def groundMasterStateF (T C w U γ S L x : Fin n) : Code n := groundReindex
  (exQ (exQ (exQ (groundMasterTripleF 7 8 9 10 ⊓ (belongsF 8 4 ⊓ (belongsF 8 3 ⊓
    (groundSupportedF 9 3 ⊓ exQ (exQ (exQ (exQ (
      groundLayerF 0 1 2 8 11 12 ⊓ (groundHistoryProjectionF 13 5 11 8 ⊓
      (belongsF 9 11 ⊓ (groundMasterOnF 11 12 3 9 ⊓ (isSubsetF 14 5 ⊓
      (groundProjectedPredenseF 12 13 14 9 ⊓ groundStrongThreadF 11 12 5 6 13 14 3 10))))))))))))))))
  ![T,C,w,U,γ,S,L,x]

theorem realize_groundMasterState (T C w U γ S L x : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMasterStateF T C w U γ S L x).Realize e v ↔
      groundMasterState (v T) (v C) (v w) (v U) (v γ) (v S) (v L) (v x) := by
  simp only [groundMasterStateF,realize_groundReindex,groundMasterState,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundMasterTriple,
    realize_belongs,realize_groundSupported,realize_groundLayer,realize_groundHistoryProjection,
    realize_groundMasterOn,realize_isSubset,realize_groundProjectedPredense,realize_groundStrongThread]
  constructor
  · rintro ⟨i,p,V,hx,hi,hu,hs,hw⟩
    exact ⟨i,p,V,hx,hi,hu,hs,hw⟩
  · rintro ⟨i,p,V,hx,hi,hu,hs⟩
    exact ⟨i,p,V,hx,hi,hu,hs.supported,hs.witness⟩

def groundMasterLink (T S L i j q V Z : M) : Prop :=
  ∀ I A, functionOn A I → graphAt A i V → graphAt A j Z → groundLaverLimitLink T S L A i j q

def groundMasterLinkF (T S L i j q V Z : Fin n) : Code n := groundReindex
  (allQ (allQ (impQ (functionOnF 9 8) (impQ (graphAtF 9 3 6) (impQ (graphAtF 9 4 7)
    (allQ (allQ (impQ (belongsF 10 1) (impQ (groundHistoryLEF 0 4 10 5)
      (impQ (exQ (exQ (graphAtF 9 4 12 ⊓ (groundRestrictionF 13 10 4 ⊓ graphAtF 12 13 11))))
        (exQ (exQ (exQ (graphAtF 9 3 13 ⊓ (groundRestrictionF 14 10 3 ⊓ graphAtF 13 14 12))) ⊓
          graphAtF 2 11 12))))))))))))
  ![T,S,L,i,j,q,V,Z]

theorem realize_groundMasterLink (T S L i j q V Z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMasterLinkF T S L i j q V Z).Realize e v ↔
      groundMasterLink (v T) (v S) (v L) (v i) (v j) (v q) (v V) (v Z) := by
  simp only [groundMasterLinkF,realize_groundReindex,groundMasterLink,groundLaverLimitLink,
    groundLaverLimitRead,exQ,impQ,allQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,realize_groundHistoryLE,
    realize_functionOn,realize_belongs,realize_groundRestriction]
  rfl

def groundMasterMove (T γ S L D x y : M) : Prop :=
  ∃ i p V j q Z, groundMasterTriple x i p V ∧ groundMasterTriple y j q Z ∧
    belongs i j ∧ isSubset p q ∧ (belongs D γ → belongs D j) ∧
    (groundDense S L D → ∀ a b, graphAt Z a b → belongs b D) ∧
    groundMasterLink T S L i j q V Z

def groundMasterMoveF (T γ S L D x y : Fin n) : Code n := groundReindex
  (exQ (exQ (exQ (exQ (exQ (exQ (groundMasterTripleF 5 7 8 9 ⊓
    (groundMasterTripleF 6 10 11 12 ⊓ (belongsF 7 10 ⊓ (isSubsetF 8 11 ⊓
      (impQ (belongsF 4 1) (belongsF 4 10) ⊓
        (impQ (groundDenseF 2 3 4) (allQ (allQ (impQ (graphAtF 12 13 14) (belongsF 14 4)))) ⊓
          groundMasterLinkF 0 2 3 7 10 11 9 12))))))))))))
  ![T,γ,S,L,D,x,y]

theorem realize_groundMasterMove (T γ S L D x y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMasterMoveF T γ S L D x y).Realize e v ↔
      groundMasterMove (v T) (v γ) (v S) (v L) (v D) (v x) (v y) := by
  simp only [groundMasterMoveF,realize_groundReindex,groundMasterMove,exQ,impQ,allQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundMasterTriple,realize_belongs,realize_isSubset,
    realize_groundDense,realize_graphAt,realize_groundMasterLink]
  rfl

variable [M ⊨ ZFC.theory]

theorem groundMasterTriple.unique (h : groundMasterTriple x i p V) (h' : groundMasterTriple x j q Z) :
    i = j ∧ p = q ∧ V = Z := by
  obtain ⟨a,hx,ha⟩ := h
  obtain ⟨b,hx',hb⟩ := h'
  obtain ⟨rfl,rfl⟩ := hx.inj hx'
  exact ⟨rfl,ha.inj hb⟩

theorem groundMasterState.unpack (h : groundMasterState T C w U γ S L x)
    (ht : groundMasterTriple x i p V) :
    belongs i γ ∧ belongs i U ∧ groundLaverLimitStage T C w U S L i p V := by
  obtain ⟨j,q,Z,ht',hs⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := ht.unique ht'
  exact hs

theorem groundMasterMove.unpack (h : groundMasterMove T γ S L D x y)
    (hx : groundMasterTriple x i p V) (hy : groundMasterTriple y j q Z) :
    belongs i j ∧ isSubset p q ∧ (belongs D γ → belongs D j) ∧
    (groundDense S L D → ∀ a b, graphAt Z a b → belongs b D) ∧
    groundMasterLink T S L i j q V Z := by
  obtain ⟨i',p',V',j',q',Z',hx',hy',hs⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := hx.unique hx'
  obtain ⟨rfl,rfl,rfl⟩ := hy.unique hy'
  exact hs

theorem groundMasterSystem.stateSpace (hm : groundMasterSystem T C w κ K U)
    (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L) :
    ∃ X, ∀ x, belongs x X ↔ groundMasterState T C w U γ S L x := by
  obtain ⟨D,V,A,ha⟩ := ground_history_parameters hm.alphabet hm.ordinal w
  obtain ⟨B,hb,_⟩ := ground_product A A
  obtain ⟨E,he,_⟩ := ground_product A B
  obtain ⟨X,hX⟩ := ground_separate E (groundMasterStateF 0 1 2 3 4 5 6 7) ![T,C,w,U,γ,S,L]
  simp only [realize_groundMasterState] at hX
  change ∀ x, belongs x X ↔ belongs x E ∧ groundMasterState T C w U γ S L x at hX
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
