module

public import Michael.Forcing.GroundClimb
public import Michael.Forcing.GroundHistoryUnion
public import Michael.Forcing.GroundRelativeLaverMaster
public import Michael.Forcing.GroundRelativeLaverFusion

/-!
# Coherent master histories at a countable-cofinality limit

I is an internally countable cofinal set of cuts of γ. At cut i, F(i)
is a master, A(i) is a persistent decision relation with values among
conditions of the full forcing. The required coherence between decisions
is local: the next decision refines an earlier one. We do not assume
that the limit exists, is a master, or forces all those decisions.

All graphs, including the two sequences, belong to the ground. In
particular the induction below uses Foundation on an internal set, not
external well-foundedness of the model's ordinals.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {T C w κ K U γ S L I F A i j k p q s x y z a b V B P R π W D : M}

/-- The history s decides x by means of the thread at i. -/
def groundLaverLimitRead (A i s x : M) : Prop :=
  ∃ V a, graphAt A i V ∧ groundRestriction a s i ∧ graphAt V a x

/-- The local requirement on successive cuts. Only the cone under the
current prefix is tested, not all conditions of the full order. -/
def groundLaverLimitLink (T S L A k j p : M) : Prop :=
  ∀ s y, belongs s S → groundHistoryLE T j s p → groundLaverLimitRead A j s y →
    ∃ x, groundLaverLimitRead A k s x ∧ graphAt L y x

structure groundLaverLimitStage (T C w U S L i p V : M) : Prop where
  supported : groundSupported p U
  witness : ∃ P R π W, groundLayer T C w i P R ∧ groundHistoryProjection π S P i ∧
    belongs p P ∧ groundMasterOn P R U p ∧ isSubset W S ∧
    groundProjectedPredense R π W p ∧ groundStrongThread P R S L π W U V

structure groundLaverLimitChain (T C w U γ S L I F A : M) : Prop where
  small : embeds I w
  cover : unionSet γ I
  cuts : isSubset I γ
  prefixes : functionOn F I
  threads : functionOn A I
  stage : ∀ i p V, graphAt F i p → graphAt A i V → groundLaverLimitStage T C w U S L i p V
  coherent : ∀ i p k q, graphAt F i p → graphAt F k q → belongs i k → isSubset p q
  step : ∀ i j p, belongs i I → graphAt F j p → belongs i j →
    ∃ k, belongs k I ∧ isSubset i k ∧ belongs k j ∧ groundLaverLimitLink T S L A k j p


/-- Only the range on the cone of p matters. In particular neither the
thread nor its next-request operation must be a member of U. -/
structure groundLaverLocalStage (T C w U S L i p V : M) : Prop where
  witness : ∃ P R π W, groundLayer T C w i P R ∧ groundHistoryProjection π S P i ∧
    belongs p P ∧ groundMasterOn P R U p ∧ isSubset W S ∧
    groundProjectedPredense R π W p ∧ groundThread P R π W V ∧
    ∀ a x, graphAt R a p → graphAt V a x → belongs x U

theorem groundLaverLimitStage.localize (h : groundLaverLimitStage T C w U S L i p V) :
    groundLaverLocalStage T C w U S L i p V := by
  obtain ⟨P,R,π,W,hP,hπ,hp,hm,hW,hd,ht⟩ := h.witness
  exact ⟨P,R,π,W,hP,hπ,hp,hm,hW,hd,ht.1,ht.2.1 p hm⟩

/-- The part of the chain used for Laver capture. Support containment
in U is separate from the countability of the union of the supports. -/
structure groundLaverLocalChain (T C w U γ S L I F A : M) : Prop where
  small : embeds I w
  cover : unionSet γ I
  cuts : isSubset I γ
  prefixes : functionOn F I
  threads : functionOn A I
  stage : ∀ i p V, graphAt F i p → graphAt A i V → groundLaverLocalStage T C w U S L i p V
  coherent : ∀ i p k q, graphAt F i p → graphAt F k q → belongs i k → isSubset p q
  step : ∀ i j p, belongs i I → graphAt F j p → belongs i j →
    ∃ k, belongs k I ∧ isSubset i k ∧ belongs k j ∧ groundLaverLimitLink T S L A k j p


theorem groundLaverLimitChain.localize (h : groundLaverLimitChain T C w U γ S L I F A) :
    groundLaverLocalChain T C w U γ S L I F A :=
  ⟨h.small,h.cover,h.cuts,h.prefixes,h.threads,
    fun i p V hp hV => (h.stage i p V hp hV).localize,h.coherent,h.step⟩

variable [M ⊨ ZFC.theory]

/-- The transition used in proper iteration, when the next request
is chosen with groundNextRequest, yields the link. A subfamily
of the request may be used, for instance to impose row decisions. -/
theorem groundNextRequest.limit_link {Q Z σ B' Y : M}
    (hn : groundNextRequest R L π V D Y)
    (hS : groundLayer T C w γ S L) (hπ : groundHistoryProjection π S P k)
    (hσ : groundHistoryProjection σ S Q j) (hQ : groundLayer T C w j Q Z)
    (hP : groundLayer T C w k P R)
    (hord : preorderOn P R) (hkj : isSubset k j) (hA : functionOn A I)
    (hv : graphAt A k V) (hv' : graphAt A j B')
    (hthread : groundThread P R π W V) (hnext : groundThread Q Z σ B B')
    (hsub : isSubset B Y) :
    groundLaverLimitLink T S L A k j p := by
  rintro s y hs _ ⟨V',a,hV',ha,hnew⟩
  obtain rfl := hA.single hV' hv'
  obtain ⟨d,hyd,had⟩ := hnext.2.1 a y hnew
  obtain ⟨_,e,x,b,hex,hyx,hyb,hbe⟩ := (hn y).mp (hsub _ (hnext.entry hnew).2)
  obtain ⟨c,_,hsc,_⟩ := hπ.1.2 s hs
  have hc := hπ.2 _ _ hsc
  have he : graphAt R c b := (hP.2.at_iff _ _).mpr
    ⟨hπ.1.value hs hsc,(hP.2.at_iff _ _ |>.mp hbe).1,
      ((hQ.2.at_iff _ _).mp had).2.2.restrict hkj
        (hc.nested ha ((hS.1 s).mp hs).1.1 hkj)
        ((hπ.2 _ _ hyb).nested (hσ.2 _ _ hyd)
          ((hS.1 y).mp ((hS.2.at_iff _ _).mp hyx).1).1.1 hkj)⟩
  have hce : graphAt R c e := hord.2.2 _ _ _ he hbe
  exact ⟨x,⟨V,c,hv,hc,hthread.2.2.1 _ _ _ hex hce⟩,hyx⟩

namespace groundLaverLocalChain

variable (h : groundLaverLocalChain T C w U γ S L I F A)
include h

omit [M ⊨ ZFC.theory] in
theorem sub (hi : belongs i I) : isSubset i γ :=
  fun d hd => (h.cover d).mpr ⟨i,hi,hd⟩

theorem history (hp : graphAt F i p) : groundHistory p i C w := by
  obtain ⟨V,hV,_⟩ := h.threads.entry (h.prefixes.domain hp)
  obtain ⟨P,R,π,W,hP,_,hp',_⟩ := (h.stage _ _ _ hp hV).witness
  exact (hP.1 _).mp hp'

theorem concatenate (hw : omegaSet w) (hγ : ordinalSet γ) (hS : groundLayer T C w γ S L) :
    ∃! q, belongs q S ∧ ∀ i p, graphAt F i p → groundRestriction p q i := by
  obtain ⟨q,⟨hq,hr⟩,hu⟩ := ground_history_chain hw h.small h.cover h.prefixes
    (fun _ _ hp => h.history hp) (fun _ hi => hγ.member (h.cuts _ hi)) h.coherent
  exact ⟨q,⟨(hS.1 _).mpr hq,hr⟩,fun s hs => hu s ⟨(hS.1 _).mp hs.1,hs.2⟩⟩

/-- Once a full condition reads x at an earlier cut, each decision
made along the same condition at a later cut must strengthen x. -/
theorem persists (hγ : ordinalSet γ) (hS : groundLayer T C w γ S L)
    (hm : groundMasterSystem T C w κ K U) (hγκ : isSubset γ κ)
    (ho : preorderOn S L) (hs : belongs s S)
    (hbelow : ∀ j p, graphAt F j p → groundHistoryLE T j s p)
    (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hj : belongs j I) (hij : isSubset i j) (hnew : groundLaverLimitRead A j s y) :
    graphAt L y x := by
  obtain ⟨D,hD⟩ := ground_separate I (isSubsetF 0 5 ⊓ exQ (exQ (exQ
    (graphAtF 1 5 6 ⊓ (groundRestrictionF 7 2 5 ⊓ (graphAtF 6 7 8 ⊓ notQ (graphAtF 3 8 4)))))))
    ![i,A,s,L,x]
  simp only [BoundedFormula.realize_inf,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,realize_isSubset,realize_graphAt,realize_groundRestriction] at hD
  change ∀ l, belongs l D ↔ belongs l I ∧ isSubset i l ∧
    ∃ V a y, graphAt A l V ∧ groundRestriction a s l ∧ graphAt V a y ∧ ¬ graphAt L y x at hD
  by_contra hbad
  obtain ⟨V,a,hV,ha,hy⟩ := hnew
  obtain ⟨l,hl,hmin⟩ := ground_minimal (show ∃ l, belongs l D from
    ⟨j,(hD j).mpr ⟨hj,hij,V,a,y,hV,ha,hy,hbad⟩⟩)
  obtain ⟨hl',hil,Z,b,t,hZ,hb,ht,hbad'⟩ := (hD l).mp hl
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hl'
  rcases ((hγ.member (h.cuts _ hi)).subset_iff_le (hγ.member (h.cuts _ hl'))).mp hil with e | e
  · obtain ⟨k,hk,hik,hkl,hstep⟩ := h.step i l p hi hp e
    obtain ⟨u,⟨Z',c,hZ',hc,hu⟩,htu⟩ := hstep _ _ hs (hbelow _ _ hp) ⟨Z,b,hZ,hb,ht⟩
    exact hmin k hkl ((hD k).mpr ⟨hk,hik,Z',c,u,hZ',hc,hu,
      fun hux => hbad' (ho.2.2 _ _ _ htu hux)⟩)
  · subst l
    obtain ⟨Z',b',hZ',hb',hx⟩ := hread
    obtain rfl := h.threads.single hZ' hZ
    obtain rfl := hb'.unique ((hS.1 _).mp hs).1.1 hb
    obtain ⟨P,R,π,W,hP,_,_,_,hW,_,hthread⟩ := (h.stage _ _ _ hp hZ).witness
    have hbR := (hm.order (hγ.member (h.cuts _ hi)) (fun d hd => hγκ _ (h.sub hi d hd)) hP).1 _ (hthread.1.entry ht).1
    have htx := hthread.1.2.2.2.1 _ _ _ _ ht hx
      ⟨_,hbR,hbR⟩
    subst t
    exact hbad' (ho.1 x (hW _ (hthread.1.entry hx).2))

end groundLaverLocalChain

namespace groundLaverLimitChain

variable (h : groundLaverLimitChain T C w U γ S L I F A)
include h

theorem sub (hi : belongs i I) : isSubset i γ :=
  fun d hd => (h.cover d).mpr ⟨i,hi,hd⟩

theorem history (hp : graphAt F i p) : groundHistory p i C w := by
  obtain ⟨V,hV,_⟩ := h.threads.entry (h.prefixes.domain hp)
  obtain ⟨P,R,π,W,hP,_,hp',_⟩ := (h.stage _ _ _ hp hV).witness
  exact (hP.1 _).mp hp'

/-- The literal union, not just a common extension modulo equivalence.
Its support is contained in the very same hull U. -/
theorem concatenate (hw : omegaSet w) (hγ : ordinalSet γ) (hS : groundLayer T C w γ S L) :
    ∃! q, belongs q S ∧ groundSupported q U ∧ ∀ i p, graphAt F i p → groundRestriction p q i := by
  obtain ⟨q,⟨hq,hr⟩,hu⟩ := ground_history_chain hw h.small h.cover h.prefixes
    (fun _ _ hp => h.history hp) (fun _ hi => hγ.member (h.cuts _ hi)) h.coherent
  refine ⟨q,⟨(hS.1 _).mpr hq,?_,hr⟩,fun s hs => hu s ⟨(hS.1 _).mp hs.1,hs.2.2⟩⟩
  rintro d ⟨x,hx,hn⟩
  obtain ⟨i,hi,hdi⟩ := (h.cover d).mp (hq.1.1.domain hx)
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨V,hV,_⟩ := h.threads.entry hi
  exact (h.stage i p V hp hV).supported d ⟨x,((hr i p hp).at_iff hq.1.1 hdi x).mpr hx,hn⟩

/-- Once a full condition reads x at an earlier cut, each decision
made along the same condition at a later cut must strengthen x. -/
theorem persists (hγ : ordinalSet γ) (hS : groundLayer T C w γ S L)
    (hm : groundMasterSystem T C w κ K U) (hγκ : isSubset γ κ)
    (ho : preorderOn S L) (hs : belongs s S)
    (hbelow : ∀ j p, graphAt F j p → groundHistoryLE T j s p)
    (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hj : belongs j I) (hij : isSubset i j) (hnew : groundLaverLimitRead A j s y) :
    graphAt L y x := by
  exact h.localize.persists hγ hS hm hγκ ho hs hbelow hi hread hj hij hnew

end groundLaverLimitChain
end Michael.Internal
