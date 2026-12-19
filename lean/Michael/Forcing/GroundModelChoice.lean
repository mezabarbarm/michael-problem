module

public import Michael.Forcing.GroundNameOperations
public import Michael.Forcing.GroundWellOrder

/-!
# Choice in the generic extension

For an internal pool U, fix an internal well-order of U. Below a
condition forcing some element of a name, look at the ground set of
possible members represented in U. Its least element is forced to
be a member by a stronger condition, and no further extension can
force a predecessor to be a member. Genericity meets this definable
test. The well-order of the ground model is used only on ground sets.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R U L A p a e : M} {G : Set M}

private def firstMember (P R L p a e : M) : Prop :=
  groundForceMem P R p e a ∧
    ∀ z, graphAt L z e → ∀ q, graphAt R q p → ¬ groundForceMem P R q z a

private def firstMemberF (P R L p a e : Fin n) : Code n :=
  groundForceMemF P R p e a ⊓
    allQ (impQ (graphAtF L.castSucc (Fin.last n) e.castSucc)
      (allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) p.castSucc.castSucc)
        (notQ (groundForceMemF P.castSucc.castSucc R.castSucc.castSucc
          (Fin.last (n+1)) (Fin.last n).castSucc a.castSucc.castSucc)))))

private theorem realize_firstMember (P R L p a e : Fin n) (v : Fin n → M) :
    (firstMemberF P R L p a e).Realize default v ↔
      firstMember (v P) (v R) (v L) (v p) (v a) (v e) := by
  simp only [firstMemberF, firstMember, allQ, impQ, notQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_graphAt, realize_groundForceMem, Fin.snoc_last, Fin.snoc_castSucc]

private theorem firstMember.strengthen {r : M} (h : firstMember P R L p a e)
    (ho : preorderOn P R) (hr : graphAt R r p) : firstMember P R L r a e :=
  ⟨h.1.strengthen ho hr,fun z hz q hq => h.2 z hz q (ho.2.2 q r p hq hr)⟩

variable [M ⊨ ZFC.theory]

private theorem possible_members (P R U q a : M) :
    ∃ S, ∀ z, belongs z S ↔ belongs z U ∧
      ∃ r, graphAt R r q ∧ groundForceMem P R r z a := by
  obtain ⟨S,hS⟩ := ground_separate U
    (exQ (graphAtF 1 5 2 ⊓ groundForceMemF 0 1 5 4 3)) ![P,R,q,a]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_graphAt, realize_groundForceMem] at hS
  exact ⟨S,hS⟩

private theorem first_conditions (P R L U a : M) :
    ∃ D, ∀ r, belongs r D ↔ belongs r P ∧
      ∃ z, belongs z U ∧ firstMember P R L r a z := by
  obtain ⟨D,hD⟩ := ground_separate P
    (exQ (belongsF 6 3 ⊓ firstMemberF 0 1 2 5 4 6)) ![P,R,L,U,a]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_firstMember] at hD
  exact ⟨D,hD⟩

private theorem choice_name (hu : namePool U P) (R L A : M) :
    ∃ C, groundName P C ∧ ∀ e p, graphAt C e p ↔
      belongs e U ∧ belongs p P ∧
        ∃ a s, graphAt A a s ∧ graphAt R p s ∧ firstMember P R L p a e := by
  obtain ⟨C,hC,hg⟩ := ground_relation_name hu
    (exQ (exQ (graphAtF 3 6 7 ⊓ (graphAtF 1 5 7 ⊓ firstMemberF 0 1 2 5 6 4)))) ![P,R,L,A]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_graphAt, realize_firstMember] at hg
  exact ⟨C,hC,hg⟩

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

/-- Density of conditions deciding a first member. The possible
members form an internal set by Separation at each strengthening. -/
private theorem meet_first (hl : groundWellOrder U L) (hp : p ∈ G)
    (he : belongs e U) (hm : groundForceMem P R p e a) :
    ∃ r ∈ G, ∃ z, belongs z U ∧ firstMember P R L r a z := by
  obtain ⟨D,hD⟩ := first_conditions P R L U a
  have hd : ∀ q, belongs q P → graphAt R q p → ∃ r, graphAt R r q ∧ belongs r D := by
    intro q hq hqp
    obtain ⟨S,hS⟩ := possible_members P R U q a
    have heS := (hS e).mpr ⟨he,q,ho.1 q hq,hm.strengthen ho hqp⟩
    obtain ⟨z,hz,hmin⟩ := hl.2.2.2 S (fun d hd => ((hS d).mp hd).1) ⟨e,heS⟩
    obtain ⟨hzU,r,hrq,hr⟩ := (hS z).mp hz
    refine ⟨r,hrq,(hD r).mpr ⟨hr.1,z,hzU,hr,?_⟩⟩
    intro d hdz s hsr hs
    have hdS := (hS d).mpr ⟨(hl.1 _ _ hdz).1,s,ho.2.2 s r q hsr hrq,hs⟩
    have hne : d ≠ z := fun e => hl.2.1 z (e ▸ hdz)
    exact hl.2.1 z (hl.2.2.1 z d z (hmin d hdS hne) hdz)
  obtain ⟨r,hr,hrD⟩ := hg.local_meet ho hp D hd
  exact ⟨r,hr,((hD r).mp hrD).2⟩

/-- A first representative in the pool. The last clause concerns
the interpreted set and is independent of the name chosen for it. -/
private def leastRepresentative (U L : M) (x : hg.Extension ho) (z : GroundName P) : Prop :=
  belongs z.val U ∧ belongs (hg.interpret ho z) x ∧
    ∀ d : GroundName P, graphAt L d.val z.val → ¬ belongs (hg.interpret ho d) x

private theorem first_value {x z : GroundName P} (hp : p ∈ G) (hz : belongs z.val U)
    (hf : firstMember P R L p x.val z.val) :
    hg.leastRepresentative ho U L (hg.interpret ho x) z := by
  refine ⟨hz,(hg.interpret_mem ho z x).mpr ⟨p,hp,hf.1⟩,?_⟩
  intro d hd hm
  obtain ⟨q,hq,hm'⟩ := (hg.interpret_mem ho d x).mp hm
  obtain ⟨r,_,hrp,hrq⟩ := hg.directed hp hq
  exact hf.2 d.val hd r hrp (hm'.strengthen ho hrq)

private theorem first_unique (hl : groundWellOrder U L)
    {x : hg.Extension ho} {z d : GroundName P}
    (hz : hg.leastRepresentative ho U L x z) (hd : hg.leastRepresentative ho U L x d) :
    z = d := by
  apply Subtype.ext
  rcases hl.total hz.1 hd.1 with h|h|h
  · exact h
  · exact (hd.2.2 z h hz.2.1).elim
  · exact (hz.2.2 d h hd.2.1).elim

/-- A single name simultaneously selects the first available
representative from each member of the disjoint family. -/
private theorem choose_family (a : GroundName P) (ha : belongs a.val U)
    (hu : namePool U P) (hl : groundWellOrder U L)
    (h : choiceFamily (hg.interpret ho a)) :
    ∃ C, choiceSet C (hg.interpret ho a) := by
  obtain ⟨c,hc,hgraph⟩ := choice_name hu R L a.val
  let C : GroundName P := ⟨c,hc⟩
  refine ⟨hg.interpret ho C,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := h.1 x hx
  obtain ⟨s,hs,b,hb,rfl⟩ := (hg.belongs_iff_entry ho x a).mp (id hx)
  let B : GroundName P := ⟨b,a.property.child hb⟩
  obtain ⟨p,hp,e,he,_⟩ := (hg.belongs_iff_entry ho y B).mp hy
  have heU := hu.child_mem (hu.child_mem ha hb) he
  obtain ⟨q,hq,z,hz,hf⟩ := hg.meet_first ho hl hp heU
    (groundForceMem.of_entry ho B.property (hg.domain hp) he)
  let Z : GroundName P := ⟨z,U,hz,hu⟩
  have hZ := hg.first_value ho (U := U) (x := B) (z := Z) hq hz hf
  obtain ⟨r,hr,hrs,hrq⟩ := hg.directed hs hq
  have hrC := (hgraph z r).mpr ⟨hz,hg.domain hr,b,s,hb,hrs,hf.strengthen ho hrq⟩
  have hzC : belongs (hg.interpret ho Z) (hg.interpret ho C) :=
    (hg.belongs_iff_entry ho _ C).mpr ⟨r,hr,z,hrC,rfl⟩
  refine ⟨hg.interpret ho Z,⟨hZ.2.1,hzC⟩,?_⟩
  rintro w ⟨hw,hwC⟩
  obtain ⟨u,huG,d,hd,rfl⟩ := (hg.belongs_iff_entry ho w C).mp hwC
  obtain ⟨hdU,_,b',s',hb',hus',hf'⟩ := (hgraph d u).mp hd
  let B' : GroundName P := ⟨b',a.property.child hb'⟩
  let D : GroundName P := ⟨d,C.property.child hd⟩
  have hD := hg.first_value ho (U := U) (x := B') (z := D) huG hdU hf'
  have hbA : belongs (hg.interpret ho B') (hg.interpret ho a) :=
    (hg.belongs_iff_entry ho _ a).mpr ⟨s',hg.upward huG hus',b',hb',rfl⟩
  have heq : hg.interpret ho B' = hg.interpret ho B := by
    rcases h.2 _ hbA _ hx with e|hne
    · exact e
    · exact (hne _ hD.2.1 hw).elim
  rw [heq] at hD
  exact congrArg (hg.interpret ho) (hg.first_unique ho hl hD hZ)

/-- Choice in the generic quotient in the disjoint-family formulation
of the ground theory. The quotient is not assumed to satisfy ZFC. -/
theorem choice_axiom : hg.Extension ho ⊨ ZF.choice := by
  apply ground_choice_realize.mpr
  intro A h
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho A
  obtain ⟨U,ha,hu⟩ := a.property
  obtain ⟨L,hl⟩ := ground_wellOrder U
  exact hg.choose_family ho a ha hu hl h

end GroundGeneric
end Michael.Internal
