module

public import Michael.Forcing.GroundMichaelPrefixBound

/-! # The finite-sequence version of the Michael topology

The underlying set consists of finite and infinite sequences. The infinite
ones are isolated. At a finite sequence s an open set contains s and all
extensions of s whose next entry is sufficiently large. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D i j k l s t x y z u r d : M}

def groundWordSet (X w : M) : Prop :=
  ∀ x, belongs x X → ∃ i, (i = w ∨ belongs i w) ∧ functionGraph x i w

def groundWordOpen (X w U : M) : Prop :=
  isSubset U X ∧ ∀ s i, belongs s U → belongs i w → functionGraph s i w →
    ∃ m, belongs m w ∧ ∀ x, belongs x X → groundAfterCut s i m x → belongs x U

def groundWordTopology (X w T : M) : Prop :=
  ∀ U, belongs U T ↔ groundWordOpen X w U

theorem ground_word_topology (hw : omegaSet w) (hx : groundWordSet X w) :
    ∃ T, groundWordTopology X w T ∧ topology X T := by
  obtain ⟨A,hA⟩ := ground_powerset X
  let φ : Code 3 := allQ (allQ (impQ
    (belongsF 3 2 ⊓ (belongsF 4 1 ⊓ functionGraphF 3 4 1))
    (exQ (belongsF 5 1 ⊓ allQ (impQ (belongsF 6 0 ⊓ groundAfterCutF 3 4 5 6)
      (belongsF 6 2))))))
  obtain ⟨T,hT⟩ := ground_separate A φ ![X,w]
  have ht : groundWordTopology X w T := by
    intro U
    simp only [hT,hA,φ,groundWordOpen,allQ,exQ,impQ,
      BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,realize_groundAfterCut,and_imp]
    rfl
  obtain ⟨z,hz,he⟩ := hw.1.1
  refine ⟨T,ht,(ht X).mpr ⟨fun _ => id,fun _ _ _ _ _ => ⟨z,hz,fun _ hx _ => hx⟩⟩,
    ⟨z,(ht z).mpr ⟨fun x h => (he x h).elim,fun x _ h _ _ => (he x h).elim⟩,he⟩,
    fun U hu => ((ht U).mp hu).1,?_,?_⟩
  · intro U hu V hv
    obtain ⟨W,hW,_⟩ := ground_intersection_set U V
    have hU := (ht U).mp hu
    have hV := (ht V).mp hv
    refine ⟨W,(ht W).mpr ⟨fun x hx => hU.1 x ((hW x).mp hx).1,?_⟩,hW⟩
    intro s i hsw hi hs
    obtain ⟨a,ha,hUa⟩ := hU.2 s i ((hW s).mp hsw).1 hi hs
    obtain ⟨b,hb,hVb⟩ := hV.2 s i ((hW s).mp hsw).2 hi hs
    obtain ⟨d,hd,had⟩ := hw.1.2 a ha
    obtain ⟨k,hk,hdk,hbk⟩ := hw.bound_step hd hb
    have hak := hdk _ ((had a).mpr (.inr rfl))
    refine ⟨k,hk,?_⟩
    rintro x hX ⟨hsx,u,hiu,hku⟩
    obtain ⟨l,_,hl⟩ := hx x hX
    have hu := hl.value ((show functionOn x l from ⟨w,hl⟩).domain hiu) hiu
    have hu' := (hw.member_ordinal hu).1
    exact (hW x).mpr ⟨hUa x hX ⟨hsx,u,hiu,hu' k hku a hak⟩,
      hVb x hX ⟨hsx,u,hiu,hu' k hku b hbk⟩⟩
  · intro A ha
    obtain ⟨W,hW⟩ := ground_union A
    refine ⟨W,(ht W).mpr ⟨?_,?_⟩,hW⟩
    · intro x hx
      obtain ⟨U,hu,hxu⟩ := (hW x).mp hx
      exact ((ht U).mp (ha U hu)).1 x hxu
    · intro s i hsw hi hs
      obtain ⟨U,hu,hnu⟩ := (hW s).mp hsw
      obtain ⟨m,hm,hmu⟩ := ((ht U).mp (ha U hu)).2 s i hnu hi hs
      exact ⟨m,hm,fun x hx h => (hW x).mpr ⟨U,hu,hmu x hx h⟩⟩

theorem groundWordTopology.isolated (ht : groundWordTopology X w T)
    (ha : belongs a X) (hf : functionGraph a w w) :
    ∃ U, belongs U T ∧ singletonSet U a := by
  obtain ⟨U,hu⟩ := doubleton_exists a a
  have hU := singleton_iff.mpr hu
  refine ⟨U,(ht U).mpr ⟨fun i hi => ((hU i).mp hi).symm ▸ ha,?_⟩,hU⟩
  intro x i hx hi hxi
  have e := (hU x).mp hx
  subst x
  exact (ground_not_self w ((hxi.domain_unique hf) ▸ hi)).elim

theorem groundWordTopology.basic (ht : groundWordTopology X w T)
    (hs : functionGraph s i w) (hm : belongs m w) :
    ∃ U, belongs U T ∧ ∀ x, belongs x U ↔ belongs x X ∧ (x = s ∨ groundAfterCut s i m x) := by
  obtain ⟨U,hU⟩ := ground_separate X (sameF 3 0 ⊔ groundAfterCutF 0 1 2 3) ![s,i,m]
  simp only [BoundedFormula.realize_sup,realize_same,realize_groundAfterCut] at hU
  have hu (x : M) : belongs x U ↔ belongs x X ∧ (x = s ∨ groundAfterCut s i m x) := hU x
  refine ⟨U,(ht U).mpr ⟨fun x hx => ((hu x).mp hx).1,?_⟩,hu⟩
  intro x j hx hj hxj
  refine ⟨m,hm,?_⟩
  rintro y hy ⟨hxy,h⟩
  refine (hu y).mpr ⟨hy,.inr ?_⟩
  rcases ((hu x).mp hx).2 with e | ⟨hsx,u,hu',hmu⟩
  · subst x
    have ei := hxj.domain_unique hs
    subst j
    exact ⟨hxy,h⟩
  · exact ⟨fun z hz => hxy z (hsx z hz),u,hu'.mono hxy,hmu⟩

end Michael.Internal
