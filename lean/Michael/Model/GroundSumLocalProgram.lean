module

public import Michael.Model.GroundSumLocalSchedule
public import Michael.Forcing.GroundClockOrbit

/-!
# Internal construction of simultaneous schedules

The input is a set of states and two set relations, not a preselected
sequence. N(n,x) says that x is allowed at time n; E(x,y) is an admissible
transition. States may carry additional data for later rows. Only one
successor of each allowed state has to exist; different initial states
and different successors need not agree with one another.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {T C w U γ S L J P V H f b B Q X N E : M}

structure groundSerialClock (w X N E : M) : Prop where
  start : ∃ e x, isEmptySet e ∧ belongs x X ∧ graphAt N e x
  step : ∀ n, belongs n w → ∀ x, belongs x X → graphAt N n x →
    ∀ m, isSuccessor n m → ∃ y, belongs y X ∧ graphAt E x y ∧ graphAt N m y

/-- The projections J,P,V,H of a state are the cut, master, reading
relation and list for the present row. In particular H is not assumed
to be a slalom indexed by the clock. -/
structure groundLaverProgram (T C w U γ S L b B Q f X N E J P V H : M) : Prop where
  serial : groundSerialClock w X N E
  cuts : functionGraph J X γ
  prefixes : functionOn P X
  threads : functionOn V X
  lists : functionOn H X
  cofinal : ∀ d, belongs d γ → ∃ n, belongs n w ∧
    ∀ x i, belongs x X → graphAt N n x → graphAt J x i → belongs d i
  stage : ∀ n x i p v D, belongs n w → belongs x X → graphAt N n x →
    graphAt J x i → graphAt P x p → graphAt V x v → graphAt H x D →
    groundLaverLocalStage T C w U S L i p v ∧
    (∀ a, graphAt f n a → embeds D a) ∧
    (∀ a y, graphAt v a y → ∃ z, belongs z D ∧ groundRowBelow L b B Q n y z)
  next : ∀ x y i j p q, belongs x X → belongs y X → graphAt E x y →
    graphAt J x i → graphAt J y j → graphAt P x p → graphAt P y q →
    belongs i j ∧ isSubset p q ∧
      ∀ v v', graphAt V x v → graphAt V y v' →
      ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' →
        groundLaverLimitLink T S L A i j q

variable [M ⊨ ZFC.theory]

/-- Internal dependent choice along a possibly nonstandard clock.
Uniformization is total on the product; the arbitrary fallback for
illegal inputs is never taken on the resulting orbit. -/
theorem groundSerialClock.run (h : groundSerialClock w X N E) (hw : omegaSet w) :
    ∃ g, functionGraph g w X ∧ (∀ n x, graphAt g n x → graphAt N n x) ∧
      ∀ n m x y, isSuccessor n m → graphAt g n x → graphAt g m y → graphAt E x y := by
  obtain ⟨e,b,he,hb,h0⟩ := h.start
  obtain ⟨A,hA,_⟩ := ground_product w X
  let φ : Code 5 := belongsF 4 0 ⊓ exQ (exQ (pairCodeF 3 5 6 ⊓
    impQ (graphAtF 1 5 6) (graphAtF 2 6 4 ⊓
      allQ (impQ (isSuccessorF 5 7) (graphAtF 1 7 4)))))
  let u : Fin 3 → M := ![X,N,E]
  have eq (d y) : φ.Realize default (Fin.snoc (Fin.snoc u d) y) ↔
      belongs y X ∧ ∃ n x, pairCode d n x ∧ (graphAt N n x →
        graphAt E x y ∧ ∀ m, isSuccessor n m → graphAt N m y) := by
    simp only [φ,u,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_graphAt,
      realize_pairCode,realize_isSuccessor,realize_belongs]
    rfl
  obtain ⟨F,hF,hsel⟩ := ground_uniformize A φ u (by
    intro d hd
    obtain ⟨n,hn,x,hx,hpair⟩ := (hA d).mp hd
    by_cases hnx : graphAt N n x
    · obtain ⟨m,hs⟩ := ground_successor n
      obtain ⟨y,hy,hy',hmy⟩ := h.step n hn x hx hnx m hs
      exact ⟨y,(eq d y).mpr ⟨hy,n,x,hpair,fun _ => ⟨hy',fun k hk =>
        hs.unique hk ▸ hmy⟩⟩⟩
    · exact ⟨x,(eq d x).mpr ⟨hx,n,x,hpair,fun h' => (hnx h').elim⟩⟩)
  simp only [eq] at hsel
  obtain ⟨g,hg,hg0,hgstep⟩ := ground_clock_orbit hw hA hb
    (hF.bounded_by (fun d y hdy => (hsel d y hdy).1))
  have gon : functionOn g w := ⟨X,hg⟩
  have step (n m x y : M) (hnm : isSuccessor n m) (hx : graphAt g n x)
      (hy : graphAt g m y) (hnx : graphAt N n x) : graphAt E x y ∧ graphAt N m y := by
    obtain ⟨d,hd,hdy⟩ := hgstep n m x y hnm hx hy
    obtain ⟨_,n',x',hd',h'⟩ := hsel d y hdy
    obtain ⟨rfl,rfl⟩ := hd.inj hd'
    exact ⟨(h' hnx).1,(h' hnx).2 m hnm⟩
  have live : ∀ n x, graphAt g n x → graphAt N n x := by
    have ind := ground_omega_induction hw
      (allQ (impQ (graphAtF 0 2 3) (graphAtF 1 2 3))) ![g,N]
    simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_graphAt] at ind
    intro n x hx
    apply ind _ _ n (gon.domain hx) x hx
    · intro t ht y hy
      obtain rfl := ht.unique he
      obtain rfl := gon.single hy (hg0 _ ht)
      exact h0
    · intro t ht ih k htk y hy
      obtain ⟨z,hz,_⟩ := gon.entry ht
      exact (step t k z y htk hz hy (ih z hz)).2
  exact ⟨g,hg,live,fun n m x y hs hx hy => (step n m x y hs hx hy (live n x hx)).1⟩

private theorem read_clock {g : M} (hg : functionGraph g w X) (hP : functionOn P X) :
    ∃ F, functionOn F w ∧
      ∀ n x p, graphAt g n x → (graphAt F n p ↔ graphAt P x p) := by
  obtain ⟨F,hf,he⟩ := ground_uniformize w (exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3))
    ![g,P] (by
      intro n hn
      obtain ⟨x,hx,hxg,_⟩ := hg.2 n hn
      obtain ⟨p,hp,_⟩ := hP.entry hx
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ⟨p,x,hxg,hp⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  have e : ∀ n p, graphAt F n p → ∃ x, graphAt g n x ∧ graphAt P x p := he
  have gon : functionOn g w := ⟨X,hg⟩
  refine ⟨F,hf,?_⟩
  intro n x p hx
  have read : ∀ q, graphAt F n q → graphAt P x q := by
    intro q hq
    obtain ⟨y,hy,hq'⟩ := e n q hq
    exact gon.single hy hx ▸ hq'
  refine ⟨read p,fun hp => ?_⟩
  obtain ⟨q,hq,_⟩ := hf.entry (gon.domain hx)
  exact hP.single (read q hq) hp ▸ hq

/-- Build all four internal graphs simultaneously from one run. -/
theorem groundLaverProgram.assemble (h : groundLaverProgram T C w U γ S L b B Q f X N E J P V H)
    (hw : omegaSet w) (hγ : ordinalSet γ) :
    ∃ I F A D, groundLaverLocalChain T C w U γ S L I F A ∧ groundSlalom w f D ∧
      groundLaverRowChoices w L b B Q I A D := by
  obtain ⟨g,hg,hlive,he⟩ := h.serial.run hw
  obtain ⟨J',hj,ej⟩ := read_clock hg (show functionOn J X from ⟨γ,h.cuts⟩)
  obtain ⟨P',hp,ep⟩ := read_clock hg h.prefixes
  obtain ⟨V',hv,ev⟩ := read_clock hg h.threads
  obtain ⟨D,hd,ed⟩ := read_clock hg h.lists
  have hs (n i p v r : M) (hn : belongs n w) (hi : graphAt J' n i)
      (hp' : graphAt P' n p) (hv' : graphAt V' n v) (hr : graphAt D n r) :
      groundLaverLocalStage T C w U S L i p v ∧ (∀ a, graphAt f n a → embeds r a) ∧
        (∀ a y, graphAt v a y → ∃ z, belongs z r ∧ groundRowBelow L b B Q n y z) := by
    obtain ⟨x,hx,hxg,_⟩ := hg.2 n hn
    exact h.stage n x i p v r hn hx (hlive _ _ hxg)
      ((ej _ _ _ hxg).mp hi) ((ep _ _ _ hxg).mp hp') ((ev _ _ _ hxg).mp hv')
      ((ed _ _ _ hxg).mp hr)
  have hc : groundLaverClock T C w U γ S L J' P' V' := by
    refine ⟨hj.bounded_by ?_,hp,hv,?_,?_,?_⟩
    · intro n i hi
      obtain ⟨x,hx,hxg,_⟩ := hg.2 n (hj.domain hi)
      exact h.cuts.value hx ((ej _ _ _ hxg).mp hi)
    · intro d hd'
      obtain ⟨n,hn,hn'⟩ := h.cofinal d hd'
      obtain ⟨x,hx,hxg,_⟩ := hg.2 n hn
      obtain ⟨i,hi,_⟩ := hj.entry hn
      exact ⟨n,i,hi,hn' x i hx (hlive _ _ hxg) ((ej _ _ _ hxg).mp hi)⟩
    · intro n i p v hi hp' hv'
      obtain ⟨r,hr,_⟩ := hd.entry (hj.domain hi)
      exact (hs _ _ _ _ _ (hj.domain hi) hi hp' hv' hr).1
    · intro n m i j p q hnm hi hj' hp' hq
      obtain ⟨x,hx,hxg,_⟩ := hg.2 n (hj.domain hi)
      obtain ⟨y,hy,hyg,_⟩ := hg.2 m (hj.domain hj')
      obtain ⟨hij,hpq,hlink⟩ := h.next x y i j p q hx hy (he n m x y hnm hxg hyg)
        ((ej _ _ _ hxg).mp hi) ((ej _ _ _ hyg).mp hj') ((ep _ _ _ hxg).mp hp')
        ((ep _ _ _ hyg).mp hq)
      exact ⟨hij,hpq,fun v v' h1 h2 => hlink v v'
        ((ev _ _ _ hxg).mp h1) ((ev _ _ _ hyg).mp h2)⟩
  have hd' : groundSlalom w f D := by
    refine ⟨hd,?_⟩
    intro n r hr
    have hn := hd.domain hr
    obtain ⟨i,hi,_⟩ := hj.entry hn
    obtain ⟨p,hp',_⟩ := hp.entry hn
    obtain ⟨v,hv',_⟩ := hv.entry hn
    exact (hs _ _ _ _ _ hn hi hp' hv' hr).2.1
  obtain ⟨I,F,A,hc',hr⟩ := hc.choices hw hγ (b := b) (B := B) (Q := Q) (by
    intro n hn v r hv' hr
    obtain ⟨i,hi,_⟩ := hj.entry hn
    obtain ⟨p,hp',_⟩ := hp.entry hn
    exact (hs _ _ _ _ _ hn hi hp' hv' hr).2.2) hd'
  exact ⟨I,F,A,D,hc',hd',hr⟩

theorem groundLaverProgram.capture {κ K : M}
    (h : groundLaverProgram T C w U γ S L b B Q f X N E J P V H)
    (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hb : belongs b S)
    (ht : groundDecisionTable L b w B Q) :
    ∃ q, graphAt L q b ∧ groundThinRows L q w B Q f := by
  obtain ⟨_,_,_,_,hc,hs,hr⟩ := h.assemble hm.omega hγ
  exact hc.thin_of_choices hm hγ hγκ hS hb ht hs hr

/-- At the first possible failure, it suffices to find a serial family
of legal one-row moves. No sequence or slalom is part of the input. -/
theorem groundSumIteration.laver_of_local_programs [Countable M] {κ K R t W I : M}
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply P R w)
    (hc : ∀ γ S L, belongs γ κ → isSubset w γ → (∀ i, ¬isSuccessor i γ) →
      (∃ X, isSubset X γ ∧ embeds X w ∧ ∀ d, belongs d γ → ¬isSubset X d) →
      groundLayer T C w γ S L →
      (∀ i, belongs i γ → ∀ Y Z, groundLayer T C w i Y Z → groundLaver Y Z w) →
      ∀ b, belongs b S → ∀ B Q, groundDecisionTable L b w B Q → groundFiniteRows L b w B Q →
      ∀ f, groundWidth w f → ∃ U X N E J F V H, groundMasterSystem T C w κ K U ∧
        groundLaverProgram T C w U γ S L b B Q f X N E J F V H) :
    groundLaver P R w := by
  apply h.laver_of_local_choices hs hm
  intro γ S L hγ hw hl hc' hS ih b hb B Q ht hf f hwf
  obtain ⟨U,X,N,E,J,F,V,H,hm',hp⟩ := hc γ S L hγ hw hl hc' hS ih b hb B Q ht hf f hwf
  obtain ⟨A,G,Z,D,hchain,hsl,hrows⟩ := hp.assemble hm'.omega (hs.second.cardinal.1.member hγ)
  exact ⟨U,A,G,Z,D,hm',hchain,hsl,hrows⟩

end Michael.Internal
