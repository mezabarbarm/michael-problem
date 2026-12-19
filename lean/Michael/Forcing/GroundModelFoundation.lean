module

public import Michael.Forcing.GroundModelEntries
import all BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms
import all BooleanValuedAnalysis.SetTheory.ZF.Foundation

/-!
# Extensionality and Foundation in the ground generic quotient

Foundation in the extension follows from internal Foundation applied to
the names in a fixed pool that can be forced to belong to the candidate
set. The ambient membership relation need not be well-founded.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R p s x y : M} {G : Set M} {n : ℕ}

theorem groundForces_inf_iff {φ ψ : Code n} {v : Fin n → M}
    (ho : preorderOn P R) (hp : belongs p P) :
    groundForces P R (φ ⊓ ψ) p v ↔ groundForces P R φ p v ∧ groundForces P R ψ p v := by
  change groundForces P R (φ.imp ψ.not).not p v ↔ _
  rw [groundForces_not_iff]
  constructor
  · rintro ⟨_,hn⟩
    constructor
    · by_contra h
      obtain ⟨q,hq,hqp,hneg⟩ := exists_ground_neg ho hp h
      exact hn q hq hqp ⟨hq,fun r hr hrq hf =>
        ((groundForces_not_iff.mp hneg).2 r hr hrq hf).elim⟩
    · by_contra h
      obtain ⟨q,hq,hqp,hneg⟩ := exists_ground_neg ho hp h
      exact hn q hq hqp ⟨hq,fun _ _ hrq _ => hneg.strengthen ho hrq⟩
  · rintro ⟨hφ,hψ⟩
    refine ⟨hp,fun q hq hqp h => ?_⟩
    rw [groundForces] at h
    have hn := h.2 q hq (ho.1 _ hq) (hφ.strengthen ho hqp)
    exact (groundForces_not_iff.mp hn).2 q hq (ho.1 _ hq) (hψ.strengthen ho hqp)

/-- If every name forced to belong to x is also forced to belong to y
below p, the corresponding inclusion equation holds in a common pool. -/
private theorem sub_of_implication {U E N : M} (ho : preorderOn P R)
    (a : atomicTables P R U E N) (hx : belongs x U) (hy : belongs y U)
    (hf : ∀ z, groundName P z → ∀ q, belongs q P → graphAt R q p →
      groundForceMem P R q z x → groundForceMem P R q z y) :
    subEquation P R N p x y := by
  intro z s hs hzs q hq hqp hqs
  have hz := a.1.child_mem hx hzs
  apply (a.forceMem_iff hq hz hy).mp
  apply hf z ⟨U,hz,a.1⟩ q hq hqp
  exact (groundForceMem.of_entry ho ⟨U,hx,a.1⟩ hs hzs).strengthen ho hqs

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

theorem extensional {u v : hg.Extension ho} (h : ∀ z, belongs z u ↔ belongs z v) : u = v := by
  obtain ⟨x,rfl⟩ := hg.interpret_surjective ho u
  obtain ⟨y,rfl⟩ := hg.interpret_surjective ho v
  let φ : Code 2 := allQ (iffQ (belongsF 2 0) (belongsF 2 1))
  have ht : φ.Realize default (hg.interpret ho ∘ ![x,y]) := by
    simp only [φ,allQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,realize_belongs]
    exact h
  obtain ⟨p,hp,hf⟩ := (hg.truth ho φ ![x,y]).mp ht
  obtain ⟨U,hx,hu⟩ := x.property
  obtain ⟨V,hy,hv⟩ := y.property
  obtain ⟨W,hw,hw'⟩ := hu.union hv
  obtain ⟨E,N,a⟩ := atomicTables_exists hw R
  have hxw := (hw' _).mpr (.inl hx)
  have hyw := (hw' _).mpr (.inr hy)
  have hp' := hg.domain hp
  apply (hg.interpret_eq ho x y).mpr
  refine ⟨p,hp,(a.forceEq_iff hp' hxw hyw).mpr ((a.2 p hp' _ hxw _ hyw).1.mpr ?_)⟩
  have hboth (z : M) (hz : groundName P z) :
      (∀ q, belongs q P → graphAt R q p → groundForceMem P R q z x.val → groundForceMem P R q z y.val) ∧
      (∀ q, belongs q P → graphAt R q p → groundForceMem P R q z y.val → groundForceMem P R q z x.val) := by
    unfold φ allQ at hf
    rw [groundForces] at hf
    obtain ⟨h₁,h₂⟩ := (groundForces_inf_iff ho hp').mp (hf.2 z hz)
    rw [groundForces] at h₁ h₂
    exact ⟨h₁.2,h₂.2⟩
  exact ⟨sub_of_implication ho a hxw hyw (fun z hz => (hboth z hz).1),
    sub_of_implication ho a hyw hxw (fun z hz => (hboth z hz).2)⟩

theorem extensionality_axiom : hg.Extension ho ⊨ ZF.extensionality := by
  change (allQ (allQ (impQ (allQ (iffQ (belongsF 2 0) (belongsF 2 1)))
    (sameF 0 1)))).Realize (default : Empty → hg.Extension ho) default
  simp only [allQ, impQ, iffQ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_belongs, realize_same]
  exact fun _ _ => hg.extensional ho

omit hg in
private theorem impossible_descent {a : M} (hp : belongs p P)
    (hm : groundForceMem P R p x a)
    (hd : ∀ u, groundName P u → ∀ q, belongs q P → graphAt R q p →
      groundForceMem P R q u a → ∃ r, belongs r P ∧ graphAt R r q ∧
        ∃ v, groundForceMem P R r v u ∧ groundForceMem P R r v a) : False := by
  obtain ⟨U,hx,hu⟩ := show groundName P x from by
    obtain ⟨_,U,_,_,hx,_,a',_⟩ := id hm
    exact ⟨U,hx,a'.1⟩
  obtain ⟨D,hD⟩ := ground_separate U
    (exQ (graphAtF 1 5 2 ⊓ groundForceMemF 0 1 5 4 3)) ![P,R,p,a]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundForceMem] at hD
  have hD' : ∀ u, belongs u D ↔ belongs u U ∧
      ∃ q, graphAt R q p ∧ groundForceMem P R q u a := hD
  obtain ⟨u,huD,hmin⟩ := ground_minimal_entry
    (show ∃ u, belongs u D from ⟨x,(hD' x).mpr ⟨hx,p,ho.1 _ hp,hm⟩⟩)
  obtain ⟨huU,q,hqp,hq⟩ := (hD' u).mp huD
  obtain ⟨r,hr,hrq,v,hvu,hva⟩ := hd u ⟨U,huU,hu⟩ q (ho.2.1 _ _ hqp).1 hqp hq
  obtain ⟨_,V,E,N,hvV,huV,b,h⟩ := hvu
  obtain ⟨w,hw,hwr,s,_,_,z,hz,hvz⟩ := (b.2 r hr v hvV u huV).2.mp h r hr (ho.1 _ hr)
  have he := (b.forceEq_iff hw hvV (b.1.child_mem huV hz)).mpr hvz
  have hza := (hva.strengthen ho hwr).congr_left he ho
  exact hmin z s hz ((hD' z).mpr ⟨hu.child_mem huU hz,w,
    ho.2.2 _ _ _ hwr (ho.2.2 _ _ _ hrq hqp),hza⟩)

theorem minimal {A : hg.Extension ho} (hne : ∃ x, belongs x A) :
    ∃ x, belongs x A ∧ ∀ y, belongs y x → ¬ belongs y A := by
  by_contra hn
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho A
  let φ : Code 1 := allQ (impQ (belongsF 1 0)
    (exQ (belongsF 2 1 ⊓ belongsF 2 0)))
  have ht : φ.Realize default (hg.interpret ho ∘ ![a]) := by
    simp only [φ,allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs]
    intro x hx
    by_contra hb
    exact hn ⟨x,hx,fun y hy hy' => hb ⟨y,hy,hy'⟩⟩
  obtain ⟨p,hp,hf⟩ := (hg.truth ho φ ![a]).mp ht
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,rfl⟩ := hg.interpret_surjective ho x
  obtain ⟨s,hs,hm⟩ := (hg.interpret_mem ho z a).mp hx
  obtain ⟨r,hr,hrp,hrs⟩ := hg.directed hp hs
  apply impossible_descent ho (hg.domain hr) (hm.strengthen ho hrs)
  intro u hu q hq hqr hqu
  unfold φ allQ at hf
  rw [groundForces] at hf
  have hi := hf.2 u hu
  unfold impQ at hi
  rw [groundForces] at hi
  have he := hi.2 q hq (ho.2.2 _ _ _ hqr hrp) hqu
  obtain ⟨b,hb,hbq,v,_,hv⟩ := (groundForces_ex_iff.mp he).2 q hq (ho.1 _ hq)
  exact ⟨b,hb,hbq,v,(groundForces_inf_iff ho hb).mp hv⟩

theorem foundation_axiom : hg.Extension ho ⊨ ZF.foundation := by
  change (allQ (impQ (exQ (belongsF 1 0))
    (exQ (belongsF 1 0 ⊓ allQ (impQ (belongsF 2 1) (notQ (belongsF 2 0))))))).Realize
      (default : Empty → hg.Extension ho) default
  simp only [allQ, exQ, impQ, notQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    realize_belongs]
  exact fun _ => hg.minimal ho

end GroundGeneric
end Michael.Internal
