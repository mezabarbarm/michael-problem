module

public import Michael.Forcing.GroundEscaping

/-! # A Lindelöf topology from an internally escaping family

Put X = K. All points outside omega are isolated. A neighbourhood of n
contains all a outside omega with F(a)(n) > m, for some m. No Hausdorff
assertion is made or needed by the internal Michael sentence. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D : M}

def groundTailAt (F K w n m a : M) : Prop :=
  belongs a K ∧ ¬belongs a w ∧ ∃ g u, graphAt F a g ∧ graphAt g n u ∧ belongs m u

def groundMichaelOpen (F K w U : M) : Prop :=
  isSubset U K ∧ ∀ n, belongs n w → belongs n U →
    ∃ m, belongs m w ∧ ∀ a, groundTailAt F K w n m a → belongs a U

def groundMichaelTopology (F K w T : M) : Prop :=
  ∀ U, belongs U T ↔ groundMichaelOpen F K w U

theorem ground_michael_topology (hw : omegaSet w) (hB : baireSpace B w) (hF : functionGraph F K B) :
    ∃ T, groundMichaelTopology F K w T ∧ topology K T := by
  obtain ⟨A,hA⟩ := ground_powerset K
  let φ : Code 4 := allQ (impQ (belongsF 4 2 ⊓ belongsF 4 3)
    (exQ (belongsF 5 2 ⊓ allQ (impQ
      (belongsF 6 1 ⊓ (notQ (belongsF 6 2) ⊓
        exQ (exQ (graphAtF 0 6 7 ⊓ (graphAtF 7 4 8 ⊓ belongsF 5 8)))))
      (belongsF 6 3)))))
  obtain ⟨T,hT⟩ := ground_separate A φ ![F,K,w]
  have ht : groundMichaelTopology F K w T := by
    intro U
    simp only [hT,hA,φ,groundMichaelOpen,groundTailAt,allQ,exQ,impQ,notQ,
      BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,and_imp]
    rfl
  obtain ⟨z,hz,he⟩ := hw.1.1
  refine ⟨T,ht,(ht K).mpr ⟨fun _ => id,fun _ _ _ => ⟨z,hz,fun _ h => h.1⟩⟩,
    ⟨z,(ht z).mpr ⟨fun x h => (he x h).elim,fun x _ h => (he x h).elim⟩,he⟩,
    fun U hu => ((ht U).mp hu).1,?_,?_⟩
  · intro U hu V hv
    obtain ⟨W,hW,_⟩ := ground_intersection_set U V
    have hU := (ht U).mp hu
    have hV := (ht V).mp hv
    refine ⟨W,(ht W).mpr ⟨fun x hx => hU.1 x ((hW x).mp hx).1,?_⟩,hW⟩
    intro n hn hnW
    obtain ⟨a,ha,hUa⟩ := hU.2 n hn ((hW n).mp hnW).1
    obtain ⟨b,hb,hVb⟩ := hV.2 n hn ((hW n).mp hnW).2
    obtain ⟨s,hs,has⟩ := hw.1.2 a ha
    obtain ⟨k,hk,hsk,hbk⟩ := hw.bound_step hs hb
    have hak := hsk _ ((has a).mpr (.inr rfl))
    refine ⟨k,hk,?_⟩
    rintro x ⟨hx,hxw,g,u,hxg,hgu,hku⟩
    have hu : belongs u w := ((hB g).mp (hF.value hx hxg)).value hn hgu
    have hu' := (hw.member_ordinal hu).1
    exact (hW x).mpr ⟨hUa x ⟨hx,hxw,g,u,hxg,hgu,hu' k hku a hak⟩,
      hVb x ⟨hx,hxw,g,u,hxg,hgu,hu' k hku b hbk⟩⟩
  · intro A ha
    obtain ⟨W,hW⟩ := ground_union A
    refine ⟨W,(ht W).mpr ⟨?_,?_⟩,hW⟩
    · intro x hx
      obtain ⟨U,hu,hxu⟩ := (hW x).mp hx
      exact ((ht U).mp (ha U hu)).1 x hxu
    · intro n hn hnW
      obtain ⟨U,hu,hnu⟩ := (hW n).mp hnW
      obtain ⟨m,hm,hmu⟩ := ((ht U).mp (ha U hu)).2 n hn hnu
      exact ⟨m,hm,fun x hx => (hW x).mpr ⟨U,hu,hmu x hx⟩⟩

theorem groundMichaelTopology.neighborhood (ht : groundMichaelTopology F K w T)
    (hn : belongs n w) (hnK : belongs n K) (hm : belongs m w) :
    ∃ U, belongs U T ∧ belongs n U ∧
      ∀ a, belongs a U → a = n ∨ groundTailAt F K w n m a := by
  obtain ⟨U,hU⟩ := ground_separate K (sameF 4 0 ⊔
    (notQ (belongsF 4 1) ⊓ exQ (exQ (graphAtF 2 4 5 ⊓ (graphAtF 5 0 6 ⊓ belongsF 3 6)))))
    ![n,w,F,m]
  have hu (a : M) : belongs a U ↔ belongs a K ∧ (a = n ∨ groundTailAt F K w n m a) := by
    simp only [hU,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_same,realize_belongs,realize_graphAt]
    change belongs a K ∧ (a = n ∨ ¬belongs a w ∧ ∃ g u, graphAt F a g ∧
      graphAt g n u ∧ belongs m u) ↔ _
    unfold groundTailAt
    tauto
  refine ⟨U,(ht U).mpr ⟨fun a ha => ((hu a).mp ha).1,?_⟩,
    (hu n).mpr ⟨hnK,.inl rfl⟩,fun a ha => ((hu a).mp ha).2⟩
  intro i hi hiU
  obtain rfl := ((hu i).mp hiU).2.resolve_right (fun h => h.2.1 hi)
  exact ⟨m,hm,fun a h => (hu a).mpr ⟨h.1,.inr h⟩⟩

end Michael.Internal
