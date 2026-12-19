module

public import Michael.Forcing.GroundModel
public import Michael.Forcing.GroundFormulaRelations

/-!
# Coherence of the two atomic forcing tables

Inside a prescribed model of ZFC, collect the names on which one equality
table fails to imply another. Every such name would have a child in the
same set. Internal Foundation rules this out even in an externally
ill-founded model. The membership equations then give agreement on
membership as well.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
    {P R U V E F N L p x y z s : M}

private theorem ground_meeting_set (A B : M) :
    ∃ D, ∀ u, belongs u D ↔ belongs u A ∧ ∃ v, belongs v u ∧ belongs v B := by
  let φ : Code 2 := exQ (belongsF (Fin.last 2) (Fin.last 1).castSucc ⊓
      belongsF (Fin.last 2) (Fin.last 0).castSucc.castSucc)
  obtain ⟨D,hD⟩ := ground_separate A φ (fun _ => B)
  refine ⟨D, fun u => ?_⟩
  simp only [hD, φ, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

/-- Every nonempty internal set contains an element with no graph entry
whose first coordinate belongs to the same set. Kuratowski pairs add two
intermediate membership steps to the descent. -/
theorem ground_minimal_entry {A : M} (hne : ∃ x, belongs x A) :
    ∃ x, belongs x A ∧ ∀ z s, graphAt x z s → ¬ belongs z A := by
  obtain ⟨U,hU⟩ := ground_union A
  obtain ⟨V,hV⟩ := ground_union U
  obtain ⟨S,hS⟩ := ground_meeting_set V A
  obtain ⟨D,hD⟩ := ground_meeting_set U S
  obtain ⟨B,hB⟩ := ground_union₂ D S
  obtain ⟨C,hC⟩ := ground_union₂ A B
  obtain ⟨x,hx,hmin⟩ := ground_minimal
    (show ∃ x, belongs x C from hne.imp fun x h => (hC x).mpr (.inl h))
  have hA : belongs x A := by
    rcases (hC x).mp hx with ha | hb
    · exact ha
    rcases (hB x).mp hb with hd | hs
    · obtain ⟨r,hr,hrS⟩ := ((hD x).mp hd).2
      exact (hmin r hr ((hC r).mpr (.inr ((hB r).mpr (.inr hrS))))).elim
    · obtain ⟨r,hr,hrA⟩ := ((hS x).mp hs).2
      exact (hmin r hr ((hC r).mpr (.inl hrA))).elim
  refine ⟨x,hA,?_⟩
  rintro z s ⟨q,hq,hpair⟩ hz
  obtain ⟨d,hd⟩ := doubleton_exists z z
  have hdq := (hpair d).mpr (.inl (singleton_iff.mpr hd))
  have hqU := (hU q).mpr ⟨x,hA,hq⟩
  have hdV := (hV d).mpr ⟨q,hqU,hdq⟩
  have hdS := (hS d).mpr ⟨hdV,z,(hd z).mpr (.inl rfl),hz⟩
  have hqD := (hD q).mpr ⟨hqU,d,hdq,hdS⟩
  exact hmin q hq ((hC q).mpr (.inr ((hB q).mpr (.inl hqD))))

private theorem disagreement_set (P U V E F : M) :
    ∃ D, ∀ x, belongs x D ↔ belongs x U ∧ belongs x V ∧
      ∃ y, belongs y U ∧ belongs y V ∧
        ∃ p, belongs p P ∧ atomLookup E p x y ∧ ¬atomLookup F p x y := by
  let φ : Code 6 := belongsF (Fin.last 5) (2 : Fin 5).castSucc ⊓
    exQ (belongsF (Fin.last 6) (1 : Fin 5).castSucc.castSucc ⊓
      (belongsF (Fin.last 6) (2 : Fin 5).castSucc.castSucc ⊓
        exQ (belongsF (Fin.last 7) (0 : Fin 5).castSucc.castSucc.castSucc ⊓
          (atomLookupF (3 : Fin 5).castSucc.castSucc.castSucc (Fin.last 7)
            (Fin.last 5).castSucc.castSucc (Fin.last 6).castSucc ⊓
            notQ (atomLookupF (4 : Fin 5).castSucc.castSucc.castSucc (Fin.last 7)
              (Fin.last 5).castSucc.castSucc (Fin.last 6).castSucc)))))
  obtain ⟨D,hD⟩ := ground_separate U φ ![P,U,V,E,F]
  refine ⟨D, fun x => ?_⟩
  simp only [hD, φ, exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_belongs, realize_atomLookup,
    Fin.snoc_last, Fin.snoc_castSucc]
  rfl


omit [M ⊨ ZFC.theory] in
private theorem lookup_swap (a : atomicTables P R U E N)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U)
    (he : atomLookup E p x y) : atomLookup E p y x := by
  have h := (a.2 p hp x hx y hy).1.mp he
  exact (a.2 p hp y hy x hx).1.mpr ⟨h.2,h.1⟩

omit [M ⊨ ZFC.theory] in
private theorem mem_of_children (a : atomicTables P R U E N)
    (b : atomicTables P R V F L) (hp : belongs p P)
    (hx : belongs x U) (hy : belongs y U) (hx' : belongs x V) (hy' : belongs y V)
    (ih : ∀ z s, graphAt y z s → ∀ q, belongs q P →
      atomLookup E q x z → atomLookup F q x z)
    (hm : atomLookup N p x y) : atomLookup L p x y := by
  apply (b.2 p hp x hx' y hy').2.mpr
  intro q hq hqp
  obtain ⟨v,hv,hvq,s,hs,hvs,z,hzs,he⟩ := (a.2 p hp x hx y hy).2.mp hm q hq hqp
  exact ⟨v,hv,hvq,s,hs,hvs,z,hzs,ih z s hzs v hv he⟩

private theorem sub_of_children (a : atomicTables P R U E N)
    (b : atomicTables P R V F L)
    (hx : belongs x U) (hy : belongs y U) (hx' : belongs x V) (hy' : belongs y V)
    (ih : ∀ z s, graphAt x z s → ∀ w t, graphAt y w t → ∀ q, belongs q P →
      atomLookup E q z w → atomLookup F q z w)
    (h : subEquation P R N p x y) : subEquation P R L p x y := by
  intro z s hs hzs q hq hqp hqs
  exact mem_of_children a b hq (a.1.child_mem hx hzs) hy (b.1.child_mem hx' hzs) hy'
    (ih z s hzs) (h z s hs hzs q hq hqp hqs)

private theorem eq_of_children (a : atomicTables P R U E N)
    (b : atomicTables P R V F L) (hp : belongs p P)
    (hx : belongs x U) (hy : belongs y U) (hx' : belongs x V) (hy' : belongs y V)
    (ih : ∀ z s, graphAt x z s → ∀ w t, graphAt y w t → ∀ q, belongs q P →
      atomLookup E q z w → atomLookup F q z w)
    (h : atomLookup E p x y) : atomLookup F p x y := by
  have hab := (a.2 p hp x hx y hy).1.mp h
  refine (b.2 p hp x hx' y hy').1.mpr
    ⟨sub_of_children a b hx hy hx' hy' ih hab.1,
     sub_of_children a b hy hx hy' hx' ?_ hab.2⟩
  intro w t hwt z s hzs q hq he
  apply lookup_swap b hq (b.1.child_mem hx' hzs) (b.1.child_mem hy' hwt)
  exact ih z s hzs w t hwt q hq
    (lookup_swap a hq (a.1.child_mem hy hwt) (a.1.child_mem hx hzs) he)

private theorem equality_inclusion (a : atomicTables P R U E N)
    (b : atomicTables P R V F L) (hp : belongs p P)
    (hx : belongs x U) (hy : belongs y U) (hx' : belongs x V) (hy' : belongs y V)
    (he : atomLookup E p x y) : atomLookup F p x y := by
  by_contra hf
  obtain ⟨D,hD⟩ := disagreement_set P U V E F
  have hne : ∃ z, belongs z D := ⟨x,(hD x).mpr ⟨hx,hx',y,hy,hy',p,hp,he,hf⟩⟩
  obtain ⟨d,hd,hmin⟩ := ground_minimal_entry hne
  obtain ⟨hu,hv,c,hcu,hcv,r,hr,her,hfr⟩ := (hD d).mp hd
  apply hfr
  refine eq_of_children a b hr hu hcu hv hcv ?_ her
  intro z s hzs w t hwt q hq hzw
  by_contra hbad
  exact hmin z s hzs ((hD z).mpr ⟨a.1.child_mem hu hzs,b.1.child_mem hv hzs,
    w,a.1.child_mem hcu hwt,b.1.child_mem hcv hwt,q,hq,hzw,hbad⟩)

private theorem membership_inclusion (a : atomicTables P R U E N)
    (b : atomicTables P R V F L) (hp : belongs p P)
    (hx : belongs x U) (hy : belongs y U) (hx' : belongs x V) (hy' : belongs y V)
    (hm : atomLookup N p x y) : atomLookup L p x y :=
  mem_of_children a b hp hx hy hx' hy'
    (fun _ _ hzs _ hq =>
      equality_inclusion a b hq hx (a.1.child_mem hy hzs) hx' (b.1.child_mem hy' hzs)) hm

/-- Any two solutions to the recursion agree on their common domain.
Only the entries at conditions and names in the domain are constrained. -/
theorem atomicTables.agree (a : atomicTables P R U E N) (b : atomicTables P R V F L)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U)
    (hx' : belongs x V) (hy' : belongs y V) :
    (atomLookup E p x y ↔ atomLookup F p x y) ∧
    (atomLookup N p x y ↔ atomLookup L p x y) :=
  ⟨⟨equality_inclusion a b hp hx hy hx' hy',equality_inclusion b a hp hx' hy' hx hy⟩,
   ⟨membership_inclusion a b hp hx hy hx' hy',membership_inclusion b a hp hx' hy' hx hy⟩⟩

theorem atomicTables.forceEq_iff (a : atomicTables P R U E N)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U) :
    groundForceEq P R p x y ↔ atomLookup E p x y := by
  constructor
  · rintro ⟨_,V,F,L,hx',hy',b,he⟩
    exact (a.agree b hp hx hy hx' hy').1.mpr he
  · exact fun he => ⟨hp,U,E,N,hx,hy,a,he⟩

theorem atomicTables.forceMem_iff (a : atomicTables P R U E N)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U) :
    groundForceMem P R p x y ↔ atomLookup N p x y := by
  constructor
  · rintro ⟨_,V,F,L,hx',hy',b,hm⟩
    exact (a.agree b hp hx hy hx' hy').2.mpr hm
  · exact fun hm => ⟨hp,U,E,N,hx,hy,a,hm⟩

end Michael.Internal
