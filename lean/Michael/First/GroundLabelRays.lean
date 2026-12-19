module

public import Michael.First.GroundLabelClosed

/-!
# Late addresses and assignment on one ray

An internally finite block can see only boundedly many lengths on any
fixed ray. Assignment beyond that bound is a definable graph in M.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelTarget (w d u N k m : M) : Prop :=
  belongs m w ∧ isSubset N m ∧ groundLabelMark d u m k

def groundLabelTargetF (w d u N k m : Fin n) : Code n :=
  belongsF m w ⊓ (isSubsetF N m ⊓ groundLabelMarkF d u m k)

theorem realize_groundLabelTarget (w d u N k m : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTargetF w d u N k m).Realize env vec ↔ groundLabelTarget (vec w) (vec d) (vec u)
      (vec N) (vec k) (vec m) := by
  simp only [groundLabelTargetF, groundLabelTarget, BoundedFormula.realize_inf, realize_belongs,
    realize_isSubset, realize_groundLabelMark]

def groundLabelPut (w d u N g p k x : M) : Prop :=
  (∃ m, groundLabelTarget w d u N k m ∧ graphAt g m x) ∨ (¬ (∃ m, groundLabelTarget w d u N k m) ∧
    graphAt p k x)

def groundLabelPutF (w d u N g p k x : Fin n) : Code n :=
  exQ (groundLabelTargetF w.castSucc d.castSucc u.castSucc N.castSucc k.castSucc (Fin.last n) ⊓
    graphAtF g.castSucc (Fin.last n) x.castSucc) ⊔ (notQ (exQ (groundLabelTargetF w.castSucc
    d.castSucc u.castSucc N.castSucc k.castSucc (Fin.last n))) ⊓ graphAtF p k x)

theorem realize_groundLabelPut (w d u N g p k x : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPutF w d u N g p k x).Realize env vec ↔ groundLabelPut (vec w) (vec d) (vec u)
      (vec N) (vec g) (vec p) (vec k) (vec x) := by
  simp only [groundLabelPutF, groundLabelPut, exQ, notQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_groundLabelTarget, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X m b u v k N g p q x y i j s t r : M}

theorem groundLabelFree.refl (b v d p : M) : groundLabelFree b v d p p :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem groundLabelSpace.index (h : groundLabelSpace w A d X) : injectiveGraph d A w := h.2.2.1

theorem groundLabelSpace.labels (h : groundLabelSpace w A d X) : groundFunctions X w w := h.2.2.2

theorem groundLabelSpace.label (h : groundLabelSpace w A d X) (hp : belongs p X) :
    functionGraph p w w := (h.labels p).mp hp

theorem groundLabelSpace.indexDomain (h : groundLabelSpace w A d X) : functionOn d A :=
  ⟨w,h.index.1⟩

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem groundLabelSpace.address (h : groundLabelSpace w A d X) (hu : belongs u A) :
    ∃ j, belongs j w ∧ functionOn u j := by
  obtain ⟨_,_,B,_,_,_,hA⟩ := h.2.1
  obtain ⟨j,hj,hf⟩ := (hA u).mp hu
  exact ⟨j,hj,B,hf⟩

theorem groundLabelSpace.nested (h : groundLabelSpace w A d X)
    (hs : belongs s A) (ht : belongs t A) (hr : belongs r A)
    (hsr : isSubset s r) (htr : isSubset t r) : isSubset s t ∨ isSubset t s := by
  obtain ⟨i,hi,hs⟩ := h.address hs
  obtain ⟨j,hj,ht⟩ := h.address ht
  obtain ⟨_,_,hr⟩ := h.address hr
  have hsr' : groundRestriction s r i := ⟨hs,hsr⟩
  have htr' : groundRestriction t r j := ⟨ht,htr⟩
  rcases ground_ordinal_compare (h.1.member_ordinal hi) (h.1.member_ordinal hj) with
    hij | rfl | hji
  · exact .inl (hsr'.nested htr' hr ((h.1.member_ordinal hj).1 _ hij)).2
  · exact .inl (hsr'.nested htr' hr (fun _ hx => hx)).2
  · exact .inr (htr'.nested hsr' hr ((h.1.member_ordinal hi).1 _ hji)).2

theorem groundLabelRay.unique (hr : groundLabelRay r u m) (hs : groundLabelRay s u m) :
    r = s := by
  have same (i : M) (hi : belongs i m) (x y : M)
      (hx : graphAt r i x) (hy : graphAt s i y) : x = y := by
    by_cases he : ∃ z, graphAt u i z
    · obtain ⟨z,hz⟩ := he
      exact (hr.1.single hx (hz.mono hr.2.1)).trans (hs.1.single (hz.mono hs.2.1) hy)
    · exact ((hr.2.2 i x hx).resolve_left he).unique ((hs.2.2 i y hy).resolve_left he)
  apply hr.1.ext hs.1
  intro i hi x
  obtain ⟨y,hy,_⟩ := hr.1.entry hi
  obtain ⟨z,hz,_⟩ := hs.1.entry hi
  exact ⟨fun hx => (same i hi x z hx hz).symm ▸ hz,fun hx => same i hi y x hy hx ▸ hy⟩

theorem groundLabelSpace.mark (h : groundLabelSpace w A d X)
    (hu : belongs u A) (hj : functionOn u j) (hm : belongs m w) (hle : isSubset j m) :
    ∃ k, groundLabelMark d u m k := by
  obtain ⟨e,o,B,he,_,hB,hA⟩ := h.2.1
  obtain ⟨l,_,hl⟩ := (hA u).mp hu
  obtain ⟨_,hg⟩ := hj
  obtain rfl := hg.domain_unique hl
  let φ : Code 3 := graphAtF 0 1 2 ⊔ (notQ (exQ (graphAtF 0 1 3)) ⊓ isEmptySetF 2)
  obtain ⟨r,hr,hr'⟩ := ground_definable_function m B φ ![u]
    (fun i x => graphAt u i x ∨ (¬ (∃ y, graphAt u i y) ∧ isEmptySet x))
    (fun _ _ => by
      simp only [φ,exQ,notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
        BoundedFormula.realize_ex,BoundedFormula.realize_not,realize_graphAt,realize_isEmptySet]
      rfl)
    (fun i _ => by
      by_cases hi : ∃ z, graphAt u i z
      · obtain ⟨z,hz⟩ := hi
        refine ⟨z,.inl hz,?_⟩
        rintro y (hy | ⟨hn,_⟩)
        · exact (show functionOn u j from ⟨B,hl⟩).single hy hz
        · exact (hn ⟨z,hz⟩).elim
      · refine ⟨e,.inr ⟨hi,he⟩,?_⟩
        rintro y (hy | ⟨_,hy⟩)
        · exact (hi ⟨y,hy⟩).elim
        · exact hy.unique he)
    (fun i _ x hx => by
      rcases hx with hx | ⟨_,hx⟩
      · exact hl.value ((show functionOn u j from ⟨B,hl⟩).domain hx) hx
      · exact (hB x).mpr (.inl (hx.unique he)))
  obtain ⟨k,hk,_⟩ := h.indexDomain.entry ((hA r).mpr ⟨m,hm,hr⟩)
  have hf : functionOn r m := ⟨B,hr⟩
  refine ⟨k,r,⟨hf,?_,?_⟩,hk⟩
  · intro a ha
    obtain ⟨i,hi,y,_,hpair⟩ := hl.1 a ha
    exact (graphAt_iff hpair r).mp ((hr' i (hle i hi) y).mpr (.inl ⟨a,ha,hpair⟩))
  · intro i x hx
    exact ((hr' i (hf.domain hx) x).mp hx).imp (fun he => ⟨x,he⟩) And.right

theorem groundLabelMark.length_unique (hk : groundLabelMark d u i k)
    (h : groundLabelSpace w A d X) (hl : groundLabelMark d u j k) : i = j := by
  obtain ⟨r,⟨⟨_,hr⟩,_⟩,hk⟩ := hk
  obtain ⟨s,⟨⟨_,hs⟩,_⟩,hl⟩ := hl
  obtain rfl := h.index.2 r s k ⟨hk,hl⟩
  exact hr.domain_unique hs

theorem groundLabelMark.unique {l : M} (hk : groundLabelMark d u i k)
    (h : groundLabelSpace w A d X) (hl : groundLabelMark d u i l) : k = l := by
  obtain ⟨r,hr,hk⟩ := hk
  obtain ⟨s,hs,hl⟩ := hl
  obtain rfl := hr.unique hs
  exact h.indexDomain.single hk hl

theorem groundLabelSpace.late (h : groundLabelSpace w A d X)
    (hu : belongs u A) (hb : belongs b w) :
    ∃ N, belongs N w ∧ ∀ m, belongs m w → isSubset N m →
      ∃ k, groundLabelMark d u m k ∧ ¬ belongs k b := by
  obtain ⟨D,hD⟩ := ground_separate w
    (exQ (belongsF 4 2 ⊓ groundLabelMarkF 0 1 3 4)) ![d,u,b]
  have hd (m : M) : belongs m D ↔ belongs m w ∧ ∃ k, belongs k b ∧ groundLabelMark d u m k := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundLabelMark]
    rfl
  have hf : groundFinite D w := by
    refine ⟨b,hb,ground_injection D b (groundLabelMarkF 0 1 2 3) ![d,u]
      (groundLabelMark d u) (fun _ _ => realize_groundLabelMark _ _ _ _ _ _) ?_ ?_ ?_⟩
    · intro m hm
      obtain ⟨_,k,_,hk⟩ := (hd m).mp hm
      exact ⟨k,hk,fun _ hl => hl.unique h hk⟩
    · intro m hm k hk
      obtain ⟨_,l,hl,hmark⟩ := (hd m).mp hm
      exact hmark.unique h hk ▸ hl
    · exact fun _ _ _ _ _ hi hj => hi.length_unique h hj
  obtain ⟨a,ha,hda⟩ := hf.bounded h.1 (fun _ hm => ((hd _).mp hm).1)
  obtain ⟨j,hj,hju⟩ := h.address hu
  obtain ⟨N,hN,hjN,haN⟩ := h.1.bound_step hj ha
  refine ⟨N,hN,?_⟩
  intro m hm hNm
  obtain ⟨k,hk⟩ := h.mark hu hju hm (fun _ h' => hNm _ (hjN _ h'))
  refine ⟨k,hk,?_⟩
  intro hkb
  have hma := hda m ((hd m).mpr ⟨hm,k,hkb,hk⟩)
  exact ground_not_self m ((h.1.member_ordinal hm).1 a (hNm a haN) m hma)

/-- Alter only the chosen ray, beyond the length protecting the initial
block. The new label on the ray of length m is g(m). -/
theorem groundLabelSpace.assign (h : groundLabelSpace w A d X)
    (hp : belongs p X) (hg : functionGraph g w w) (hu : graphAt v j u)
    (hl : ∀ m, belongs m w → isSubset N m →
      ∃ k, groundLabelMark d u m k ∧ ¬ belongs k b) :
    ∃ q, belongs q X ∧ groundLabelFree b v d p q ∧
      ∀ m k, groundLabelTarget w d u N k m → ∀ x, graphAt g m x → graphAt q k x := by
  have hfun := h.label hp
  obtain ⟨q,hq,he⟩ := ground_definable_function w w (groundLabelPutF 0 1 2 3 4 5 6 7)
    ![w,d,u,N,g,p] (groundLabelPut w d u N g p)
    (fun _ _ => realize_groundLabelPut _ _ _ _ _ _ _ _ _ _)
    (fun k hk => by
      by_cases ht : ∃ m, groundLabelTarget w d u N k m
      · obtain ⟨m,hm⟩ := ht
        obtain ⟨x,_,hx,huniq⟩ := hg.2 m hm.1
        refine ⟨x,.inl ⟨m,hm,hx⟩,?_⟩
        rintro y (⟨l,hL,hy⟩ | ⟨hn,_⟩)
        · exact huniq y (hL.2.2.length_unique h hm.2.2 ▸ hy)
        · exact (hn ⟨m,hm⟩).elim
      · obtain ⟨x,_,hx,huniq⟩ := hfun.2 k hk
        refine ⟨x,.inr ⟨ht,hx⟩,?_⟩
        rintro y (⟨l,hL,_⟩ | ⟨_,hy⟩)
        · exact (ht ⟨l,hL⟩).elim
        · exact huniq y hy)
    (fun k hk _ hx => by
      rcases hx with ⟨m,hm,hx⟩ | ⟨_,hx⟩
      · exact hg.value hm.1 hx
      · exact hfun.value hk hx)
  have hpf : functionOn p w := ⟨w,hfun⟩
  refine ⟨q,(h.labels q).mpr hq,⟨?_,?_⟩,?_⟩
  · intro k hk x hx
    apply (he k (hpf.domain hx) x).mpr
    refine .inr ⟨?_,hx⟩
    rintro ⟨m,hm,hNm,hmark⟩
    obtain ⟨l,hl,hn⟩ := hl m hm hNm
    exact hn (hmark.unique h hl ▸ hk)
  · intro s k hs hn x hx
    apply (he k (hpf.domain hx) x).mpr
    refine .inr ⟨?_,hx⟩
    rintro ⟨m,_,_,r,hr,hrk⟩
    obtain rfl := h.index.2 r s k ⟨hrk,hs⟩
    exact hn ⟨j,u,hu,hr.2.1⟩
  · intro m k ht x hx
    obtain ⟨r,_,hr⟩ := ht.2.2
    have hk := h.index.1.value (h.indexDomain.domain hr) hr
    exact (he k hk x).mpr (.inl ⟨m,ht,hx⟩)

/-- An internal response exceeding the challenge at every coordinate. -/
theorem groundLabelSpace.escape (h : groundLabelSpace w A d X) {f : M} (hf : belongs f X) :
    ∃ x, belongs x X ∧ groundLabelEscapes x f w := by
  have hf' := h.label hf
  obtain ⟨x,hx,hx'⟩ := ground_definable_function w w
    (exQ (graphAtF 0 1 3 ⊓ isSuccessorF 3 2)) ![f]
    (fun n b => ∃ a, graphAt f n a ∧ isSuccessor a b)
    (fun _ _ => by
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_isSuccessor]
      rfl)
    (fun n hn => by
      obtain ⟨a,ha,hfa,hu⟩ := hf'.2 n hn
      obtain ⟨b,_,hb⟩ := h.1.1.2 a ha
      refine ⟨b,⟨a,hfa,hb⟩,?_⟩
      rintro c ⟨d,hd,hc⟩
      obtain rfl := hu d hd
      exact hc.unique hb)
    (fun n hn b hb => by
      obtain ⟨a,hfa,hs⟩ := hb
      obtain ⟨c,hc,hac⟩ := h.1.1.2 _ (hf'.value hn hfa)
      exact hac.unique hs ▸ hc)
  refine ⟨x,(h.labels x).mpr hx,?_⟩
  intro n hn
  obtain ⟨a,ha,hfa,_⟩ := hf'.2 n hn
  obtain ⟨b,_,hb⟩ := h.1.1.2 a ha
  have hxb := (hx' n hn b).mpr ⟨a,hfa,hb⟩
  exact ⟨n,hn,fun _ h => h,fun hle => ground_not_self a
    (hle b a hxb hfa a ((hb a).mpr (.inr rfl)))⟩

/-- The value at m bounds all digits of the response before m, using
the internal finiteness of m and Choice. -/
theorem groundLabelSpace.envelope (h : groundLabelSpace w A d X) (hx : belongs x X) :
    ∃ g, functionGraph g w w ∧ ∀ m z, graphAt g m z → groundValuesBound x m z := by
  have hx' := h.label hx
  have ht (m : M) (hm : belongs m w) : ∃ z, belongs z w ∧ groundValuesBound x m z := by
    obtain ⟨f,hf,hfx⟩ := ground_graph_restrict x m w (fun i hi => by
      obtain ⟨y,hy,he,_⟩ := hx'.2 i (h.1.transitive m hm i hi)
      exact ⟨y,hy,he⟩) (fun i hi _ _ => hx'.single (h.1.transitive m hm i hi))
    obtain ⟨z,hz,hz'⟩ := h.1.finite_values_bounded hm hf
    have hr : groundRestriction f x m := ⟨⟨w,hf⟩,hfx⟩
    exact ⟨z,hz,fun i y hi hy => hz' i y hi ((hr.at_iff ⟨w,hx'⟩ hi y).mpr hy)⟩
  obtain ⟨g,hg,he⟩ := ground_uniformize w
    (belongsF 3 0 ⊓ groundValuesBoundF 1 2 3) ![w,x] (fun m hm => by
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundValuesBound]
      exact ht m hm)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundValuesBound] at he
  obtain ⟨_,hf⟩ := hg
  refine ⟨g,⟨?_,?_⟩,fun m z h => (he m z h).2⟩
  · intro a ha
    obtain ⟨m,hm,z,_,hpair⟩ := hf.1 a ha
    exact ⟨m,hm,z,(he m z ⟨a,ha,hpair⟩).1,hpair⟩
  · intro m hm
    obtain ⟨z,_,hz,hu⟩ := hf.2 m hm
    exact ⟨z,(he m z hz).1,hz,hu⟩

end Michael.Internal
