module

public import Michael.First.GroundLabelFusion
public import Michael.Forcing.GroundPathWidth

/-!
# Internally finite paths through fusion states

The children of a state are indexed by the natural numbers. A path
records the sequence of indices chosen on the way from the root.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelRoute (F t i p : M) : Prop :=
  ∀ k, belongs k i → ∀ l, isSuccessor k l → ∀ a b j, graphAt p k a → graphAt p l b → graphAt t k j
    → groundLabelEdge F a j b

def groundLabelRouteF (F t i p : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) i.castSucc) (allQ (impQ (isSuccessorF (Fin.last n).castSucc
    (Fin.last (n+1))) (allQ (allQ (allQ (impQ (graphAtF (l5 p) (l4 (Fin.last n)) (Fin.last
    (n+2)).castSucc.castSucc) (impQ (graphAtF (l5 p) (l3 (Fin.last (n+1))) (Fin.last
    (n+3)).castSucc) (impQ (graphAtF (l5 t) (l4 (Fin.last n)) (Fin.last (n+4))) (groundLabelEdgeF
    (l5 F) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+4)) (Fin.last (n+3)).castSucc))))))))))

theorem realize_groundLabelRoute (F t i p : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRouteF F t i p).Realize env vec ↔ groundLabelRoute (vec F) (vec t) (vec i) (vec p)
      := by
  simp only [groundLabelRouteF, groundLabelRoute, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_isSuccessor, realize_graphAt,
    realize_groundLabelEdge, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelWalk (S F x t i y : M) : Prop :=
  ∃ n p, isSuccessor i n ∧ functionGraph p n S ∧ (∀ e, isEmptySet e → graphAt p e x) ∧
    groundLabelRoute F t i p ∧ graphAt p i y

def groundLabelWalkF (S F x t i y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (isSuccessorF i.castSucc.castSucc (Fin.last n).castSucc ⊓ (functionGraphF (Fin.last
    (n+1)) (Fin.last n).castSucc S.castSucc.castSucc ⊓ (allQ (impQ (isEmptySetF (Fin.last (n+2)))
    (graphAtF (Fin.last (n+1)).castSucc (Fin.last (n+2)) (l3 x))) ⊓ (groundLabelRouteF
    F.castSucc.castSucc t.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)) ⊓ graphAtF
    (Fin.last (n+1)) i.castSucc.castSucc y.castSucc.castSucc)))))

theorem realize_groundLabelWalk (S F x t i y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWalkF S F x t i y).Realize env vec ↔ groundLabelWalk (vec S) (vec F) (vec x) (vec
      t) (vec i) (vec y) := by
  simp only [groundLabelWalkF, groundLabelWalk, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_isSuccessor, realize_functionGraph, realize_isEmptySet, realize_graphAt,
    realize_groundLabelRoute, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelPath (S F x t y : M) : Prop :=
  ∃ i, functionOn t i ∧ groundLabelWalk S F x t i y

def groundLabelPathF (S F x t y : Fin n) : Code n :=
  exQ (functionOnF t.castSucc (Fin.last n) ⊓ groundLabelWalkF S.castSucc F.castSucc x.castSucc
    t.castSucc (Fin.last n) y.castSucc)

theorem realize_groundLabelPath (S F x t y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPathF S F x t y).Realize env vec ↔ groundLabelPath (vec S) (vec F) (vec x) (vec t)
      (vec y) := by
  simp only [groundLabelPathF, groundLabelPath, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_functionOn, realize_groundLabelWalk, Fin.snoc_last,
    Fin.snoc_castSucc]

variable {w A d X D H E S J L F C P Q V G v j k s t x y f b i z U : M}

theorem groundLabelWalk.endpoint (h : groundLabelWalk S F x t i y) : belongs y S := by
  obtain ⟨n,p,hs,hp,_,_,hy⟩ := h
  exact hp.value ((hs _).mpr (.inr rfl)) hy

variable [M ⊨ ZFC.theory]

theorem groundLabelWalk.start (F : M) (hx : belongs x S) {e : M} (he : isEmptySet e) :
    groundLabelWalk S F x e e x := by
  obtain ⟨n,hn⟩ := ground_successor e
  have h0 : functionGraph e e S :=
    ⟨fun a ha => (he a ha).elim,fun a ha => (he a ha).elim⟩
  obtain ⟨p,hp,_,hx'⟩ := ground_append_function hn h0 hx
  exact ⟨n,p,hn,hp,fun a ha => he.unique ha ▸ hx',fun a ha => (he a ha).elim,hx'⟩

theorem groundLabelRun.edge_single (h : groundLabelRun w A d X D H E S J L F)
    (hy : groundLabelEdge F x j y) (hz : groundLabelEdge F x j z) : y = z := by
  obtain ⟨C,f,hf,hy⟩ := hy
  obtain ⟨C',f',hf',hz⟩ := hz
  obtain ⟨rfl,rfl⟩ := h.rows.atom_single hf hf'
  exact (show functionOn f w from ⟨S,h.children hf⟩).single hy hz

theorem groundLabelWalk.append (h : groundLabelRun w A d X D H E S J L F)
    (hw : groundLabelWalk S F x t i y) (hi : belongs i w) (ht : functionOn t i)
    (hs : isSuccessor i k) (hf : functionOn s k) (hts : isSubset t s)
    (hj : graphAt s i j) (he : groundLabelEdge F y j z) :
    groundLabelWalk S F x s k z := by
  have hzs := h.forward _ _ _ hw.endpoint he
  obtain ⟨n,p,hn,hp,h0,hroute,hy⟩ := hw
  obtain rfl := hs.unique hn
  obtain ⟨l,hl⟩ := ground_successor k
  obtain ⟨q,hq,hpq,hz⟩ := ground_append_function hl hp hzs
  have hr : groundRestriction p q k := ⟨⟨S,hp⟩,hpq⟩
  have hr' : groundRestriction t s i := ⟨ht,hts⟩
  refine ⟨l,q,hl,hq,fun e he => (h0 e he).mono hpq,?_,hz⟩
  intro a ha b hb u v r hu hv hrb
  have hu' := (hr.at_iff ⟨S,hq⟩ ha u).mpr hu
  rcases (hs _).mp ha with hai | rfl
  · have hbk : belongs b k := by
      have hbl := functionOn.domain (f := q) (A := l) ⟨S,hq⟩ hv
      rcases (hl _).mp hbl with hb' | rfl
      · exact hb'
      · have hia := (hb i).mp ((hs i).mpr (.inr rfl))
        rcases hia with hia | rfl
        · have hle : isSubset a i := by
            exact (h.space.1.member_ordinal hi).1 _ hai
          exact (ground_not_self i (hle _ hia)).elim
        · exact (ground_not_self _ hai).elim
    exact hroute a hai b hb u v r hu' ((hr.at_iff ⟨S,hq⟩ hbk v).mpr hv)
      ((hr'.at_iff hf hai r).mpr hrb)
  · obtain rfl := hs.unique hb
    obtain rfl := (show functionOn p k from ⟨S,hp⟩).single hy hu'
    obtain rfl := (show functionOn q l from ⟨S,hq⟩).single hz hv
    obtain rfl := hf.single hj hrb
    exact he

theorem groundLabelWalk.unique (h : groundLabelRun w A d X D H E S J L F)
    (hi : belongs i w) (ht : functionOn t i)
    (hy : groundLabelWalk S F x t i y) (hz : groundLabelWalk S F x t i z) : y = z := by
  obtain ⟨n,p,hn,hp,hp0,hpr,hpy⟩ := hy
  obtain ⟨n',q,hn',hq,hq0,hqr,hqz⟩ := hz
  obtain rfl := hn.unique hn'
  have hpf : functionOn p n := ⟨S,hp⟩
  have hqf : functionOn q n := ⟨S,hq⟩
  let φ : Code 3 := exQ (exQ (graphAtF 0 2 3 ⊓ (graphAtF 1 2 4 ⊓ notQ (sameF 3 4))))
  obtain ⟨B,hB⟩ := ground_separate n φ ![p,q]
  have mem (a : M) : belongs a B ↔ belongs a n ∧
      ∃ b c, graphAt p a b ∧ graphAt q a c ∧ b ≠ c := by
    simp only [hB,φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_graphAt,realize_same]
    rfl
  by_contra hne
  have hiB := (mem _).mpr ⟨(hn _).mpr (.inr rfl),y,z,hpy,hqz,hne⟩
  obtain ⟨a,ha,hmin⟩ := ground_minimal (show ∃ a, belongs a B from ⟨i,hiB⟩)
  obtain ⟨han,b,c,hb,hc,hbc⟩ := (mem _).mp ha
  have haw : belongs a w := ((hn _).mp han).elim (h.space.1.transitive _ hi _)
    (fun he => he.symm ▸ hi)
  rcases h.space.1.zero_or_successor haw with he | ⟨l,_,hl⟩
  · exact hbc ((hpf.single hb (hp0 _ he)).trans (hqf.single (hq0 _ he) hc))
  have hla := (hl l).mpr (.inr rfl)
  have hli : belongs l i := by
    rcases (hn _).mp han with ha | rfl
    · exact (h.space.1.member_ordinal hi).1 _ ha _ hla
    · exact hla
  have hln := (hn _).mpr (.inl hli)
  obtain ⟨u,hu,_⟩ := hpf.entry hln
  obtain ⟨v,hv,_⟩ := hqf.entry hln
  obtain rfl : u = v := by
    by_contra hne'
    exact hmin _ hla ((mem _).mpr ⟨hln,u,v,hu,hv,hne'⟩)
  obtain ⟨j,hj,_⟩ := ht.entry hli
  exact hbc (h.edge_single (hpr _ hli _ hl _ _ _ hu hb hj) (hqr _ hli _ hl _ _ _ hv hc hj))

theorem groundLabelPath.unique (h : groundLabelRun w A d X D H E S J L F)
    (ht : groundFiniteSequence t w w)
    (hy : groundLabelPath S F x t y) (hz : groundLabelPath S F x t z) : y = z := by
  obtain ⟨i,hi,ht⟩ := ht
  obtain ⟨_,⟨_,htu⟩,hwy⟩ := hy
  obtain ⟨_,⟨_,htv⟩,hwz⟩ := hz
  obtain rfl := ht.domain_unique htu
  obtain rfl := ht.domain_unique htv
  exact groundLabelWalk.unique h hi ⟨w,ht⟩ hwy hwz

end Michael.Internal
