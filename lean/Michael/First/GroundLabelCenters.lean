module

public import Michael.First.GroundLabelSide

/-!
# Sparse terminal families for internal fusion

No rich family can be uniformly bounded on all the addresses in a
cylinder. A terminal family witnesses its test while reserving one
cylinder on which such a bound holds, even in its closure.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelLimit (w X P y : M) : Prop :=
  belongs y X ∧ ∀ s, groundFiniteSequence s w w → isSubset s y → groundLabelHits P s

def groundLabelLimitF (w X P y : Fin n) : Code n :=
  belongsF y X ⊓ allQ (impQ (groundFiniteSequenceF (Fin.last n) w.castSucc w.castSucc) (impQ
    (isSubsetF (Fin.last n) y.castSucc) (groundLabelHitsF P.castSucc (Fin.last n))))

theorem realize_groundLabelLimit (w X P y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLimitF w X P y).Realize env vec ↔ groundLabelLimit (vec w) (vec X) (vec P) (vec y)
      := by
  simp only [groundLabelLimitF, groundLabelLimit, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs,
    realize_groundFiniteSequence, realize_isSubset, realize_groundLabelHits, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelHull (w X P Q : M) : Prop :=
  ∀ y, belongs y Q ↔ groundLabelLimit w X P y

def groundLabelHullF (w X P Q : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Q.castSucc) (groundLabelLimitF w.castSucc X.castSucc
    P.castSucc (Fin.last n)))

theorem realize_groundLabelHull (w X P Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelHullF w X P Q).Realize env vec ↔ groundLabelHull (vec w) (vec X) (vec P) (vec Q)
      := by
  simp only [groundLabelHullF, groundLabelHull, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_belongs, realize_groundLabelLimit, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelLimited (d u b y : M) : Prop :=
  ∀ s k, graphAt d s k → isSubset u s → groundLabelBelow y k b k

def groundLabelLimitedF (d u b y : Fin n) : Code n :=
  allQ (allQ (impQ (graphAtF d.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (impQ
    (isSubsetF u.castSucc.castSucc (Fin.last n).castSucc) (groundLabelBelowF y.castSucc.castSucc
    (Fin.last (n+1)) b.castSucc.castSucc (Fin.last (n+1))))))

theorem realize_groundLabelLimited (d u b y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLimitedF d u b y).Realize env vec ↔ groundLabelLimited (vec d) (vec u) (vec b)
      (vec y) := by
  simp only [groundLabelLimitedF, groundLabelLimited, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_graphAt, realize_isSubset, realize_groundLabelBelow,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRayBound (d u b i c : M) : Prop :=
  ∀ m, isSuccessor i m → ∀ k, groundLabelMark d u m k → graphAt b k c

def groundLabelRayBoundF (d u b i c : Fin n) : Code n :=
  allQ (impQ (isSuccessorF i.castSucc (Fin.last n)) (allQ (impQ (groundLabelMarkF
    d.castSucc.castSucc u.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (graphAtF
    b.castSucc.castSucc (Fin.last (n+1)) c.castSucc.castSucc))))

theorem realize_groundLabelRayBound (d u b i c : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRayBoundF d u b i c).Realize env vec ↔ groundLabelRayBound (vec d) (vec u) (vec b)
      (vec i) (vec c) := by
  simp only [groundLabelRayBoundF, groundLabelRayBound, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_isSuccessor, realize_groundLabelMark, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSparse (w A d X P : M) : Prop :=
  ∀ Q, groundLabelCondition w A d X Q → ¬ (∀ y, belongs y Q → groundLabelLimit w X P y)

def groundLabelSparseF (w A d X P : Fin n) : Code n :=
  allQ (impQ (groundLabelConditionF w.castSucc A.castSucc d.castSucc X.castSucc (Fin.last n))
    (notQ (allQ (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc) (groundLabelLimitF
    w.castSucc.castSucc X.castSucc.castSucc P.castSucc.castSucc (Fin.last (n+1)))))))

theorem realize_groundLabelSparse (w A d X P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSparseF w A d X P).Realize env vec ↔ groundLabelSparse (vec w) (vec A) (vec d)
      (vec X) (vec P) := by
  simp only [groundLabelSparseF, groundLabelSparse, allQ, impQ, notQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_groundLabelCondition,
    realize_belongs, realize_groundLabelLimit, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCenter (w A d X v P C : M) : Prop :=
  isSubset C P ∧ groundLabelTest w A d X v C ∧ groundLabelSparse w A d X C

def groundLabelCenterF (w A d X v P C : Fin n) : Code n :=
  isSubsetF C P ⊓ (groundLabelTestF w A d X v C ⊓ groundLabelSparseF w A d X C)

theorem realize_groundLabelCenter (w A d X v P C : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCenterF w A d X v P C).Realize env vec ↔ groundLabelCenter (vec w) (vec A) (vec d)
      (vec X) (vec v) (vec P) (vec C) := by
  simp only [groundLabelCenterF, groundLabelCenter, BoundedFormula.realize_inf, realize_isSubset,
    realize_groundLabelTest, realize_groundLabelSparse]

variable {w A d X P Q v t C E u r a b m i y s k : M}

theorem groundLabelHull.contains (hh : groundLabelHull w X P Q) (hp : isSubset P X) :
    isSubset P Q :=
  fun y hy => (hh _).mpr ⟨hp y hy,fun _ _ hs => ⟨y,hy,hs⟩⟩

theorem groundLabelHull.hits (hh : groundLabelHull w X P Q) (hp : isSubset P X)
    (hs : groundFiniteSequence s w w) : groundLabelHits Q s ↔ groundLabelHits P s := by
  constructor
  · rintro ⟨y,hy,hsy⟩
    exact ((hh _).mp hy).2 s hs hsy
  · rintro ⟨y,hy,hsy⟩
    exact ⟨y,hh.contains hp y hy,hsy⟩

theorem groundLabelHull.closed (hh : groundLabelHull w X P Q) (hp : isSubset P X) :
    groundLabelClosed w X Q :=
  ⟨fun _ hy => ((hh _).mp hy).1,fun _ hy hm =>
    (hh _).mpr ⟨hy,fun s hs hsy => (hh.hits hp hs).mp (hm s hs hsy)⟩⟩

theorem groundLabelHull.minimal (hh : groundLabelHull w X P Q) (hc : groundLabelClosed w X E)
    (hpe : isSubset P E) : isSubset Q E := by
  intro y hy
  obtain ⟨hy,hlim⟩ := (hh _).mp hy
  apply hc.2 y hy
  intro s hs hsy
  obtain ⟨z,hz,hsz⟩ := hlim s hs hsy
  exact ⟨z,hpe _ hz,hsz⟩

variable [M ⊨ ZFC.theory]

theorem ground_label_hull (w X P : M) : ∃! Q, groundLabelHull w X P Q := by
  obtain ⟨Q,hQ⟩ := ground_separate X (groundLabelLimitF 0 1 2 3) ![w,X,P]
  have hq : groundLabelHull w X P Q := by
    intro y
    simp only [hQ,realize_groundLabelLimit]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  exact ⟨Q,hq,fun _ h => extensionality fun y => (h y).trans (hq y).symm⟩

theorem groundLabelLimit.limited (h : groundLabelSpace w A d X)
    (hp : ∀ z, belongs z P → groundLabelLimited d u b z)
    (hy : groundLabelLimit w X P y) : groundLabelLimited d u b y := by
  intro s k hk hus p c hp' hc
  have hkw := h.index.1.value (h.indexDomain.domain hk) hk
  obtain ⟨m,hm,hsm⟩ := h.1.1.2 k hkw
  obtain ⟨v,hv,hr⟩ := groundFiniteSequence.restrict (h.label hy.1) (h.1.transitive _ hm) hm
  obtain ⟨z,hz,hvz⟩ := hy.2 _ hv hr.2
  have hvp := (hr.at_iff ⟨w,h.label hy.1⟩ ((hsm _).mpr (.inr rfl)) p).mpr hp'
  exact hp z hz s k hk hus p c (hvp.mono hvz) hc

theorem groundLabelSpace.ray_bound (h : groundLabelSpace w A d X)
    (hb : belongs b X) (r : M) :
    ∃ f, belongs f X ∧ ∀ i c, graphAt f i c → groundLabelRayBound d r b i c := by
  have aux (i : M) : ∃ c, belongs c w ∧ groundLabelRayBound d r b i c := by
    by_cases hex : ∃ m k, isSuccessor i m ∧ groundLabelMark d r m k
    · obtain ⟨m,k,hm,hk⟩ := hex
      have hkw : belongs k w := by
        obtain ⟨_,_,hk⟩ := hk
        exact h.index.1.value (h.indexDomain.domain hk) hk
      obtain ⟨c,hc,hbc,_⟩ := (h.label hb).2 k hkw
      refine ⟨c,hc,?_⟩
      intro n hn l hl
      obtain rfl := hm.unique hn
      exact hk.unique h hl ▸ hbc
    · obtain ⟨e,he,_⟩ := h.1.1.1
      exact ⟨e,he,fun m hm k hk => (hex ⟨m,k,hm,hk⟩).elim⟩
  obtain ⟨f,hf,he⟩ := ground_uniformize w
    (belongsF 5 0 ⊓ groundLabelRayBoundF 1 2 3 4 5) ![w,d,r,b] (by
      intro i _
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelRayBound]
      exact aux i)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelRayBound] at he
  obtain ⟨_,hf⟩ := hf
  exact ⟨f,(h.labels _).mpr (hf.restrict_range fun i c he' => (he i c he').1),
    fun i c hf' => (he i c hf').2⟩

/-- No condition is bounded on an entire cylinder of addresses. -/
theorem groundLabelCondition.unlimited (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hu : belongs u A) (hb : belongs b X) :
    ¬ ∀ y, belongs y P → groundLabelLimited d u b y := by
  intro hlim
  obtain ⟨e,he,hem⟩ := h.1.1.1
  have hfe : functionGraph e e A :=
    ⟨fun z hz => (hem z hz).elim,fun z hz => (hem z hz).elim⟩
  obtain ⟨v,hv,hi,hpop⟩ := h.add_reserved hu he hfe
    (fun _ _ _ _ hx => (hem _ (functionOn.domain (f := e) (A := e) ⟨A,hfe⟩ hx)).elim)
    (fun _ _ hx => (hem _ (functionOn.domain (f := e) (A := e) ⟨A,hfe⟩ hx)).elim)
  have ht := hp.2.2.all h.1 hp.2.1 hv hi
  obtain ⟨_,_,r,_,hur,N,hN,hwin⟩ := (groundLabelTest.step h.1 hpop hp.1.1).mp ht
  obtain ⟨f,hf,hb'⟩ := h.ray_bound hb r
  obtain ⟨x,Q,⟨_,hx,hqp,hw⟩,ht⟩ := hwin f hf
  obtain ⟨y,hy⟩ := (groundLabelTest.empty hem).mp ht
  obtain ⟨n,hn,hn',hnot⟩ := hx N hN
  obtain ⟨m,k,hm,hk,hd⟩ := (hw y hy).2 n hn hn'
  apply hnot
  intro p c hp' hc
  have hbc := hb' n c hc m hm k hk
  obtain ⟨s,hs,hsk⟩ := hk
  obtain ⟨z,_,hyz,_⟩ := (h.label (hp.1.1 _ (hqp y hy))).2 k
    (h.index.1.value (h.indexDomain.domain hsk) hsk)
  have hpz := hd n ((hm n).mpr (.inr rfl)) p z hp' hyz
  have hzc := hlim y (hqp y hy) s k hsk (fun a ha => hs.2.1 a (hur a ha)) z c hyz hbc
  exact fun l hl => hzc l (hpz l hl)

theorem groundLabelSparse.of_limited (h : groundLabelSpace w A d X)
    (hu : belongs u A) (hb : belongs b X)
    (hc : ∀ y, belongs y C → groundLabelLimited d u b y) : groundLabelSparse w A d X C :=
  fun _ hp hlim => hp.unlimited h hu hb fun y hy => (hlim y hy).limited h hc

/-- Keep the outside bound chosen at the first turn of a winning test. -/
theorem groundLabelTest.bound (h : groundLabelSpace w A d X)
    (hv : groundFiniteSequence v A w) (hp : isSubset P X) (ht : groundLabelTest w A d X v P) :
    ∃ b C, belongs b X ∧ isSubset C P ∧ groundLabelTest w A d X v C ∧
      ∀ y, belongs y C → groundLabelOutside v d b y := by
  obtain ⟨j,hj,hv⟩ := hv
  rcases h.1.zero_or_successor hj with he | ⟨i,hi,hs⟩
  · have hev : isEmptySet v := by
      intro z hz
      obtain ⟨x,hx,_,_,_⟩ := hv.1 _ hz
      exact he x hx
    obtain ⟨b,hb⟩ := (groundLabelTest.empty hev).mp ht
    obtain ⟨C,hC⟩ := doubleton_exists b b
    have hconst (y : M) (hy : belongs y C) : y = b := ((hC y).mp hy).elim id id
    refine ⟨b,C,hp _ hb,fun y hy => (hconst y hy).symm ▸ hb,
      (groundLabelTest.empty hev).mpr ⟨b,(hC b).mpr (.inl rfl)⟩,?_⟩
    intro y hy s k _ _ a c ha hc
    obtain rfl := hconst y hy
    obtain rfl := (show functionOn y w from ⟨w,h.label (hp _ hb)⟩).single ha hc
    exact fun _ hz => hz
  · obtain ⟨t,u,_,_,_,hpop⟩ := groundLabelPop.decompose h.1 hi hs hv
    obtain ⟨b,hb,r,hr,hur,N,hN,hwin⟩ := (groundLabelTest.step h.1 hpop hp).mp ht
    obtain ⟨C,hC⟩ := ground_separate P (groundLabelOutsideF 0 1 2 3) ![v,d,b]
    simp only [realize_groundLabelOutside] at hC
    have hcp : isSubset C P := fun y hy => ((hC y).mp hy).1
    refine ⟨b,C,hb,hcp,?_,fun y hy => ((hC y).mp hy).2⟩
    apply (groundLabelTest.step h.1 hpop (fun y hy => hp y (hcp y hy))).mpr
    refine ⟨b,hb,r,hr,hur,N,hN,?_⟩
    intro f hf
    obtain ⟨x,Q,⟨hx,hes,hqp,ho⟩,hq⟩ := hwin f hf
    exact ⟨x,Q,⟨hx,hes,fun y hy => (hC _).mpr ⟨hqp y hy,(ho y hy).1⟩,ho⟩,hq⟩

theorem groundLabelCondition.center (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) : ∃ C, groundLabelCenter w A d X v P C := by
  obtain ⟨k,hk,hv⟩ := hv
  obtain ⟨e,_,he⟩ := h.1.1.1
  obtain ⟨_,_,_,_,_,_,hA⟩ := h.2.1
  obtain ⟨r,t,hr,_,ht,href,hind,ha⟩ := h.reserve (hA.empty h.1 he) hk hv hi
  have hs : groundFiniteSequence t A w := ⟨k,hk,ht⟩
  have htest := hp.2.2.all h.1 hp.2.1 hs hind
  obtain ⟨b,C,hb,hcp,hc,hb'⟩ := htest.bound h hs hp.1.1
  refine ⟨C,hcp,hc.refines h hk ht hv href (fun y hy => hp.1.1 _ (hcp _ hy)),
    groundLabelSparse.of_limited h hr hb ?_⟩
  intro y hy s l hsl hrs
  apply hb' y hy s l hsl
  rintro ⟨i,u,hu,hus⟩
  have hua := ht.value (functionOn.domain (f := t) (A := k) ⟨A,ht⟩ hu) hu
  exact (h.nested hr hua (h.indexDomain.domain hsl) hrs hus).elim (ha i u hu).1 (ha i u hu).2

end Michael.Internal
