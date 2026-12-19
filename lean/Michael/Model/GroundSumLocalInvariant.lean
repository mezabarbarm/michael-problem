module

public import Michael.Model.GroundSumLocalProgram
public import Michael.Forcing.GroundRelativeLaverTaggedGuards
public import Michael.Forcing.GroundRelativeLaverPredensityFits

/-!
# The invariant for the internal recursion at a countable limit

At time n, J(n) is the cut, H(n) the list and F(J(n)) the family of
word tables. A state is just a prefix p and a reading relation v. It
contains no previously selected sequence, no choice of future decisions
and no generic filter. Only the readings below p must satisfy the whole
word bound. A new guarded request is allowed to depend on this state.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {k : ℕ}
variable {T C w U γ S L J H F f b B W n m i j p q v v' D Y K κ : M}

def groundLaverSafe (T C w U S B H Y i p v : M) : Prop :=
  ∃ P R π X, groundLayer T C w i P R ∧ groundHistoryProjection π S P i ∧
    belongs p P ∧ groundMasterOn P R U p ∧ isSubset X S ∧
    groundProjectedPredense R π X p ∧ groundThread P R π X v ∧
    ∀ a x, graphAt R a p → graphAt v a x → belongs x U ∧ groundWordFits w B R Y H a x

def groundLaverSafeF (T C w U S B H Y i p v : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (groundLayerF 0 1 2 8 11 12 ⊓ (groundHistoryProjectionF 13 4 11 8 ⊓
    (belongsF 9 11 ⊓ (groundMasterOnF 11 12 3 9 ⊓ (isSubsetF 14 4 ⊓
    (groundProjectedPredenseF 12 13 14 9 ⊓ (groundThreadF 11 12 13 14 10 ⊓
    allQ (allQ (impQ (graphAtF 12 15 9) (impQ (graphAtF 10 15 16)
      (belongsF 16 3 ⊓ groundWordFitsF 2 5 12 7 6 15 16)))))))))))))))
  ![T,C,w,U,S,B,H,Y,i,p,v]

theorem realize_groundLaverSafe [M ⊨ ZFC.theory] (T C w U S B H Y i p v : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundLaverSafeF T C w U S B H Y i p v).Realize e u ↔
    groundLaverSafe (u T) (u C) (u w) (u U) (u S) (u B) (u H) (u Y) (u i) (u p) (u v) := by
  simp only [groundLaverSafeF,groundLaverSafe,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_groundLayer,
    realize_groundHistoryProjection,realize_groundMasterOn,realize_isSubset,
    realize_groundProjectedPredense,realize_groundThread,realize_groundWordFits]
  rfl

def groundLaverGood (T C w U S L b B W J H F n p v : M) : Prop :=
  ∃ i D Y, graphAt J n i ∧ graphAt H n D ∧ graphAt F i Y ∧
    groundLaverSafe T C w U S B H Y i p v ∧
    ∀ a x, graphAt v a x → ∃ z, belongs z D ∧ groundRowBelow L b B W n x z

def groundLaverGoodF (T C w U S L b B W J H F n p v : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (graphAtF 9 12 15 ⊓ (graphAtF 10 12 16 ⊓ (graphAtF 11 15 17 ⊓
    (groundLaverSafeF 0 1 2 3 4 7 10 17 15 13 14 ⊓
    allQ (allQ (impQ (graphAtF 14 18 19)
      (exQ (belongsF 20 16 ⊓ groundRowBelowF 5 6 7 8 12 19 20)))))))))))
  ![T,C,w,U,S,L,b,B,W,J,H,F,n,p,v]

theorem realize_groundLaverGood [M ⊨ ZFC.theory] (T C w U S L b B W J H F n p v : Fin k)
    (e : Empty → M) (u : Fin k → M) :
    (groundLaverGoodF T C w U S L b B W J H F n p v).Realize e u ↔
      groundLaverGood (u T) (u C) (u w) (u U) (u S) (u L) (u b) (u B) (u W) (u J)
        (u H) (u F) (u n) (u p) (u v) := by
  simp only [groundLaverGoodF,groundLaverGood,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_groundLaverSafe,
    realize_groundRowBelow]
  rfl

def groundLaverLimitReadF (A i s x : Fin k) : Code k := groundReindex
  (exQ (exQ (graphAtF 0 1 4 ⊓ (groundRestrictionF 5 2 1 ⊓ graphAtF 4 5 3)))) ![A,i,s,x]

theorem realize_groundLaverLimitRead (A i s x : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundLaverLimitReadF A i s x).Realize e u ↔ groundLaverLimitRead (u A) (u i) (u s) (u x) := by
  simp only [groundLaverLimitReadF,groundLaverLimitRead,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_groundRestriction]
  rfl

def groundLaverLimitLinkF (T S L A i j q : Fin k) : Code k := groundReindex
  (allQ (allQ (impQ (belongsF 7 1) (impQ (groundHistoryLEF 0 5 7 6)
    (impQ (groundLaverLimitReadF 3 5 7 8)
      (exQ (groundLaverLimitReadF 3 4 7 9 ⊓ graphAtF 2 8 9))))))) ![T,S,L,A,i,j,q]

theorem realize_groundLaverLimitLink (T S L A i j q : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundLaverLimitLinkF T S L A i j q).Realize e u ↔
      groundLaverLimitLink (u T) (u S) (u L) (u A) (u i) (u j) (u q) := by
  simp only [groundLaverLimitLinkF,groundLaverLimitLink,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_groundHistoryLE,
    realize_groundLaverLimitRead]
  rfl

theorem groundLaverSafe.stage (h : groundLaverSafe T C w U S B H Y i p v) (L : M) :
    groundLaverLocalStage T C w U S L i p v := by
  obtain ⟨P,R,π,X,hP,hπ,hp,hm,hX,hd,ht,hfit⟩ := h
  exact ⟨P,R,π,X,hP,hπ,hp,hm,hX,hd,ht,fun a x ha hx => (hfit a x ha hx).1⟩

theorem groundLaverSafe.domain (h : groundLaverSafe T C w U S B H Y i p v) : functionOn p i := by
  obtain ⟨P,R,π,X,hP,_,hp,_⟩ := h
  exact ((hP.1 p).mp hp).1.1

variable [M ⊨ ZFC.theory]

/-- It suffices to produce local tagged guards for each allowed state,
not a new state, a new master or any internal choice function. -/
theorem groundLaverSafe.advance {P R π X Q Z σ τ G Y' : M}
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π X v) (hpre : groundProjectedPredense R π X p)
    (hG : groundTaggedGuardPossible R L v p G)
    (hg : groundTaggedGuards S σ Z U G R τ) (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hσ : groundHistoryProjection σ S Q j) (hτ : groundHistoryProjection τ Q P i)
    (hτ' : GroundProjection τ Q Z P R) (hadv : groundLocalAdvance P R Q Z τ U)
    (hj : graphAt J m j) (hD : graphAt H m D) (hY : graphAt F j Y')
    (hrow : ∀ c y t, groundTaggedGuard G c y t → ∃ z, belongs z D ∧ groundRowBelow L b B W m y z)
    (hsafe : ∀ c y t, groundTaggedGuard G c y t → ∀ d a, graphAt τ d a →
      graphAt Z d t → graphAt R a c → groundWordFits w B Z Y' H d y) :
    ∃ q v', groundLaverGood T C w U S L b B W J H F m q v' ∧ isSubset p q ∧
      ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' → groundLaverLimitLink T S L A i j q := by
  obtain ⟨q,v',hs,hr,hread,hfit,hlink⟩ := hG.advance hg ho hz hS hQ hσ hτ hτ' hadv hp hm ht hpre
    hrow (groundWordFits w B Z Y' H) hsafe
  obtain ⟨Q',Z',π',X',hQ',hπ',hq,hm',hX',hd',ht',hu'⟩ := hs.witness
  obtain ⟨rfl,rfl⟩ := hQ.unique hQ'
  exact ⟨q,v',⟨j,D,Y',hj,hD,hY,⟨Q,Z,π',X',hQ,hπ',hq,hm',hX',hd',ht',
    fun a x ha hx => ⟨hu' a x ha hx,hfit a x ha hx⟩⟩,hread⟩,hr.2,hlink⟩


private theorem split_states {g X : M} (hg : functionGraph g w X)
    (hp : ∀ n x, graphAt g n x → ∃ p v, pairCode x p v) :
    ∃ P V, functionOn P w ∧ functionOn V w ∧
      ∀ n x p v, graphAt g n x → graphAt P n p → graphAt V n v → pairCode x p v := by
  obtain ⟨P,hP,he⟩ := ground_uniformize w (exQ (graphAtF 0 1 3 ⊓ exQ (pairCodeF 3 2 4)))
    ![g] (by
      intro n hn
      obtain ⟨x,_,hx,_⟩ := hg.2 n hn
      obtain ⟨p,v,h⟩ := hp n x hx
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_pairCode]
      exact ⟨p,x,hx,v,h⟩)
  obtain ⟨V,hV,he'⟩ := ground_uniformize w (exQ (graphAtF 0 1 3 ⊓ exQ (pairCodeF 3 4 2)))
    ![g] (by
      intro n hn
      obtain ⟨x,_,hx,_⟩ := hg.2 n hn
      obtain ⟨p,v,h⟩ := hp n x hx
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_pairCode]
      exact ⟨v,x,hx,p,h⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_pairCode] at he he'
  have ee : ∀ n p, graphAt P n p → ∃ x, graphAt g n x ∧ ∃ v, pairCode x p v := he
  have ee' : ∀ n v, graphAt V n v → ∃ x, graphAt g n x ∧ ∃ p, pairCode x p v := he'
  have hon : functionOn g w := ⟨X,hg⟩
  refine ⟨P,V,hP,hV,?_⟩
  intro n x p v hx hp' hv
  obtain ⟨x',hx',v',e⟩ := ee n p hp'
  obtain ⟨x'',hx'',p',e'⟩ := ee' n v hv
  obtain rfl := hon.single hx hx'
  obtain rfl := hon.single hx hx''
  exact (e.inj e').2 ▸ e

private theorem state_domain {p i j : M} (hi : functionOn p i) (hj : functionOn p j) : i = j := by
  apply extensionality
  intro x
  constructor
  · intro h
    obtain ⟨_,hx,_⟩ := hi.entry h
    exact hj.domain hx
  · intro h
    obtain ⟨_,hx,_⟩ := hj.entry h
    exact hi.domain hx

private theorem state_edges (X T S L : M) :
    ∃ E, ∀ x y, graphAt E x y ↔ belongs x X ∧ belongs y X ∧
      ∃ p v q v' i j, pairCode x p v ∧ pairCode y q v' ∧
        functionOn p i ∧ functionOn q j ∧ isSubset p q ∧
        ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' →
          groundLaverLimitLink T S L A i j q := by
  obtain ⟨E,hE⟩ := groundLocalRequest.relation X X
    (exQ (exQ (exQ (exQ (exQ (exQ (pairCodeF 3 5 6 ⊓ (pairCodeF 4 7 8 ⊓
      (functionOnF 5 9 ⊓ (functionOnF 7 10 ⊓ (isSubsetF 5 7 ⊓
      allQ (allQ (impQ (functionOnF 12 11) (impQ (graphAtF 12 9 6)
        (impQ (graphAtF 12 10 8) (groundLaverLimitLinkF 0 1 2 12 9 10 7))))))))))))))))
    ![T,S,L]
  simp only [allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode,
    realize_groundLaverLimitLink,realize_functionOn,realize_isSubset] at hE
  exact ⟨E,hE⟩

private theorem state_vertices (X T C w U S L b B W J H F : M) :
    ∃ N, ∀ n x, graphAt N n x ↔ belongs n w ∧ belongs x X ∧
      ∃ p v, pairCode x p v ∧ groundLaverGood T C w U S L b B W J H F n p v := by
  obtain ⟨N,hN⟩ := groundLocalRequest.relation w X (exQ (exQ (pairCodeF 13 14 15 ⊓
      groundLaverGoodF 0 1 2 3 4 5 6 7 8 9 10 11 12 14 15))) ![T,C,w,U,S,L,b,B,W,J,H,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
    realize_groundLaverGood] at hN
  exact ⟨N,hN⟩


/-- Internal recursion from the concrete whole-word invariant.
The transition proof may be external: its graph is not an input. -/
theorem groundLaverGood.assemble
    (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L)
    (hj : functionGraph J w γ)
    (hinc : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j)
    (hco : ∀ d, belongs d γ → ∃ n i, graphAt J n i ∧ belongs d i)
    (hs : groundSlalom w f H)
    (hstart : ∃ e p v, isEmptySet e ∧ groundLaverGood T C w U S L b B W J H F e p v)
    (hstep : ∀ n m i j p v, belongs n w → isSuccessor n m → graphAt J n i → graphAt J m j →
      groundLaverGood T C w U S L b B W J H F n p v →
      ∃ q v', groundLaverGood T C w U S L b B W J H F m q v' ∧ isSubset p q ∧
        ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' →
          groundLaverLimitLink T S L A i j q) :
    ∃ I G A, groundLaverLocalChain T C w U γ S L I G A ∧
      groundLaverRowChoices w L b B W I A H := by
  obtain ⟨D,Y,A,ha⟩ := ground_history_parameters hm.alphabet hm.ordinal w
  obtain ⟨X,hX,_⟩ := ground_product A A
  obtain ⟨N,hN⟩ := state_vertices X T C w U S L b B W J H F
  obtain ⟨E,hE⟩ := state_edges X T S L
  have hon : functionOn J w := ⟨γ,hj⟩
  have hγD := (ha.cut_iff hm.ordinal hγ).mpr hγκ
  have pack (n p v : M) (hn : belongs n w) (good : groundLaverGood T C w U S L b B W J H F n p v) :
      ∃ x, belongs x X ∧ graphAt N n x ∧ pairCode x p v := by
    obtain ⟨x,hx⟩ := pairCode_exists p v
    have hx' : belongs x X := by
      obtain ⟨i,d,t,hi,_,_,⟨P,R,π,Y',hP,_,hp,_,hY,_,ht,_⟩,_⟩ := good
      have hiD := (ha.cuts i).mpr (.inl (hγκ i (hj.value hn hi)))
      have hpa := ha.stage hiD hP.1
      refine (hX x).mpr ⟨p,ha.point _ (hpa p hp),v,ha.relations v ?_,hx⟩
      intro z hz
      obtain ⟨a,ha',y,hy,he⟩ := ht.1 z hz
      exact ⟨a,hpa a ha',y,ha.stage hγD hS.1 y (hY y hy),he⟩
    exact ⟨x,hx',(hN n x).mpr ⟨hn,hx',p,v,hx,good⟩,hx⟩
  have dom (n p v i : M) (good : groundLaverGood T C w U S L b B W J H F n p v)
      (hi : graphAt J n i) : functionOn p i := by
    obtain ⟨_,_,_,hi',_,_,h,_⟩ := good
    exact hon.single hi' hi ▸ h.domain
  have serial : groundSerialClock w X N E := by
    constructor
    · obtain ⟨e,p,v,he,hgood⟩ := hstart
      obtain ⟨e',he',hee⟩ := hm.omega.1.1
      obtain rfl := he.unique hee
      obtain ⟨x,hx,hNx,_⟩ := pack e p v he' hgood
      exact ⟨e,x,he,hx,hNx⟩
    · intro n hn x hx hnx m hnm
      obtain ⟨m',hm',hmm⟩ := hm.omega.1.2 n hn
      obtain rfl := hnm.unique hmm
      obtain ⟨_,_,p,v,hpv,hgood⟩ := (hN n x).mp hnx
      obtain ⟨i,hi,_⟩ := hon.entry hn
      obtain ⟨j,hj',_⟩ := hon.entry hm'
      obtain ⟨q,v',hgood',hsub,hlink⟩ := hstep n m i j p v hn hnm hi hj' hgood
      obtain ⟨y,hy,hmy,hqv⟩ := pack m q v' hm' hgood'
      exact ⟨y,hy,(hE x y).mpr ⟨hx,hy,p,v,q,v',i,j,hpv,hqv,dom n p v i hgood hi,
        dom m q v' j hgood' hj',hsub,hlink⟩,hmy⟩
  obtain ⟨g,hg,live,step⟩ := serial.run hm.omega
  obtain ⟨P,V,hP,hV,read⟩ := split_states hg (by
    intro n x hx
    obtain ⟨_,_,p,v,hpv,_⟩ := (hN n x).mp (live n x hx)
    exact ⟨p,v,hpv⟩)
  have good (n p v : M) (hp : graphAt P n p) (hv : graphAt V n v) :
      groundLaverGood T C w U S L b B W J H F n p v := by
    obtain ⟨x,_,hx,_⟩ := hg.2 n (hP.domain hp)
    obtain ⟨_,_,p',v',h',hgood⟩ := (hN n x).mp (live n x hx)
    obtain ⟨rfl,rfl⟩ := (read n x p v hx hp hv).inj h'
    exact hgood
  have hc : groundLaverClock T C w U γ S L J P V := by
    refine ⟨hj,hP,hV,hco,?_,?_⟩
    · intro n i p v hi hp hv
      obtain ⟨_,_,_,hi',_,_,h,_⟩ := good n p v hp hv
      obtain rfl := hon.single hi hi'
      exact h.stage L
    · intro n m i j p q hnm hi hj' hp hq
      obtain ⟨x,_,hx,_⟩ := hg.2 n (hP.domain hp)
      obtain ⟨y,_,hy,_⟩ := hg.2 m (hP.domain hq)
      obtain ⟨_,_,p',v,q',v',i',j',h1,h2,hpi,hqj,hsub,hlink⟩ := (hE x y).mp (step n m x y hnm hx hy)
      obtain ⟨u,hu,_⟩ := hV.entry (hP.domain hp)
      obtain ⟨u',hu',_⟩ := hV.entry (hP.domain hq)
      obtain ⟨rfl,rfl⟩ := (read n x p u hx hp hu).inj h1
      obtain ⟨rfl,rfl⟩ := (read m y q u' hy hq hu').inj h2
      obtain rfl := state_domain (dom n p u i (good n p u hp hu) hi) hpi
      obtain rfl := state_domain (dom m q u' j (good m q u' hq hu') hj') hqj
      refine ⟨hinc n m i j hnm hi hj',hsub,?_⟩
      intro a a' ha' ha''
      obtain rfl := hV.single hu ha'
      obtain rfl := hV.single hu' ha''
      exact hlink
  apply hc.choices hm.omega hγ _ hs
  intro n hn v d hv hd
  obtain ⟨p,hp,_⟩ := hP.entry hn
  obtain ⟨_,_,_,_,hd',_,_,hrow⟩ := good n p v hp hv
  obtain rfl := hs.1.single hd hd'
  exact hrow

end Michael.Internal
