module

public import Michael.Forcing.GroundLocalization
public import Michael.Forcing.GroundModelZFC

/-!
# Reading the trace of a name in a proper prefix

A name x gives an internal family of Boolean values for membership
of the checked elements of A. When these values are constant on the
fibres of a projection, a name in the smaller order reads precisely
the intersection with the checked set A, for every generic filter.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t K D A w B κ I C T F Q S b x a : M}

def groundMemberValue (P R t x a D : M) : Prop :=
  ∃ c, checkedName P t a c ∧ ∀ p, belongs p D ↔ groundForceMem P R p c x

def groundMemberValueF (P R t x a D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let c := Fin.last n
  let p := Fin.last (n+1)
  exQ (checkedNameF P.castSucc t.castSucc a.castSucc c ⊓
    allQ (iffQ (belongsF p (l D)) (groundForceMemF (l P) (l R) p c.castSucc (l x))))

theorem realize_groundMemberValue (P R t x a D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMemberValueF P R t x a D).Realize e v ↔
      groundMemberValue (v P) (v R) (v t) (v x) (v a) (v D) := by
  simp only [groundMemberValueF,groundMemberValue,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_iff,
    realize_checkedName,realize_groundForceMem,realize_belongs,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundMemberValue.at_iff (h : groundMemberValue P R t x a D)
    (ho : forcingOrder P R t) (p : M) :
    belongs p D ↔ groundForceMem P R p (ho.check a).val x := by
  obtain ⟨c,hc,he⟩ := h
  exact (hc.unique (ho.checked a)) ▸ he p

theorem ground_member_value (ho : forcingOrder P R t) (x a : M) :
    ∃! D, groundMemberValue P R t x a D := by
  obtain ⟨D,hD⟩ := ground_separate P (groundForceMemF 0 1 4 2 3) ![P,R,(ho.check a).val,x]
  have he (p : M) : belongs p D ↔ groundForceMem P R p (ho.check a).val x := by
    rw [hD,realize_groundForceMem]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  exact ⟨D,⟨_,ho.checked a,he⟩,fun _ h => extensionality fun p =>
    (h.at_iff ho p).trans (he p).symm⟩

theorem groundMemberValue.regular (h : groundMemberValue P R t x a D)
    (ho : forcingOrder P R t) : groundRegular P R D := by
  have hlow : groundLower P R D := ⟨fun p hp => ((h.at_iff ho p).mp hp).1,
    fun p q hqp hp => (h.at_iff ho q).mpr (((h.at_iff ho p).mp hp).strengthen ho.preorder hqp)⟩
  refine ⟨hlow,fun p => ⟨fun hp => ⟨hlow.1 _ hp,fun q hqp =>
    ⟨q,ho.1 q (ho.2.1 _ _ hqp).1,hlow.2 p q hqp hp⟩⟩,?_⟩⟩
  rintro ⟨hp,hd⟩
  apply (h.at_iff ho p).mpr
  apply groundForceMem.of_dense ho.preorder hp
  intro q _ hqp
  obtain ⟨r,hrq,hr⟩ := hd q hqp
  exact ⟨r,hlow.1 r hr,hrq,(h.at_iff ho r).mp hr⟩

/-- A prefix name whose entries are the checked members of A at the
projected conditions. No assumption of fibre constancy is needed for
this construction. -/
theorem GroundProjection.trace_name (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (A x : M) :
    ∃ z : GroundName Q, ∀ u q, graphAt z.val u q ↔
      ∃ a, belongs a A ∧ checkedName Q b a u ∧
        ∃ p, graphAt F p q ∧ groundForceMem P R p (ho.check a).val x := by
  obtain ⟨U,hA,hu⟩ := (hs.checked A).is_name
  let φ : Code 10 := exQ (belongsF 10 7 ⊓ (checkedNameF 4 5 10 8 ⊓ exQ (graphAtF 6 11 9 ⊓
    exQ (checkedNameF 0 2 10 12 ⊓ groundForceMemF 0 1 11 12 3))))
  obtain ⟨z,hz,he⟩ := ground_relation_name hu φ ![P,R,t,x,Q,b,F,A]
  have eq (u q : M) : graphAt z u q ↔ belongs u U ∧ belongs q Q ∧
      ∃ a, belongs a A ∧ checkedName Q b a u ∧
        ∃ p, graphAt F p q ∧ ∃ c, checkedName P t a c ∧ groundForceMem P R p c x := by
    simp only [he,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_checkedName,realize_graphAt,realize_groundForceMem]
    rfl
  refine ⟨⟨z,hz⟩,fun u q => (eq u q).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,a,ha,hc,p,hpq,c,hc',hm⟩
    exact ⟨a,ha,hc,p,hpq,(hc'.unique (ho.checked a)) ▸ hm⟩
  · rintro ⟨a,ha,hc,p,hpq,hm⟩
    obtain ⟨v,hv,hv'⟩ := (hs.checked A).child ha
    exact ⟨(hv.unique hc) ▸ hu.child_mem hA hv',hf.graph.value hm.1 hpq,
      a,ha,hc,p,hpq,_,ho.checked a,hm⟩

/-- The same name in the prefix works for all generic filters. -/
theorem GroundProjection.trace (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (A : M) (x : GroundName P)
    (hd : ∀ a, belongs a A → ∀ D, groundMemberValue P R t x.val a D → groundDepends F D) :
    ∃ z : GroundName Q, ∀ {G : Set M} (hg : GroundGeneric P R G),
      let hq := hg.project ho.preorder hf
      isSubset (hq.interpret hs.preorder z) (hq.embed hs A) ∧
      ∀ a, belongs a A → (belongs (hg.embed ho a) (hg.interpret ho.preorder x) ↔
        belongs (hq.embed hs a) (hq.interpret hs.preorder z)) := by
  obtain ⟨z,hz⟩ := hf.trace_name ho hs A x.val
  refine ⟨z,fun {G} hg => ?_⟩
  let hq := hg.project ho.preorder hf
  constructor
  · intro u hu
    obtain ⟨q,_,v,hv,rfl⟩ := (hq.belongs_iff_entry hs.preorder u z).mp hu
    obtain ⟨a,ha,hc,_⟩ := (hz v q).mp hv
    exact (hq.belongs_embed_iff hs _ A).mpr ⟨a,ha,(hq.checked_eq hs hc (hs.checked a)).mpr rfl⟩
  · intro a ha
    constructor
    · intro h
      obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder (ho.check a) x).mp h
      obtain ⟨q,hq',hpq,_⟩ := hf.graph.2 p (hg.domain hp)
      exact (hq.interpret_mem hs.preorder (hs.check a) z).mpr
        ⟨q,⟨p,hp,hpq⟩,groundForceMem.of_entry hs.preorder z.property hq'
          ((hz _ _).mpr ⟨a,ha,hs.checked a,p,hpq,hm⟩)⟩
    · intro h
      obtain ⟨q,⟨p,hp,hpq⟩,u,hu,hau⟩ := (hq.belongs_iff_entry hs.preorder _ z).mp h
      obtain ⟨a',_,hc,p',hpq',hm⟩ := (hz u q).mp hu
      obtain rfl := (hq.checked_eq hs (hs.checked a) hc).mp hau
      obtain ⟨D,hD,_⟩ := ground_member_value ho x.val a
      exact (hg.interpret_mem ho.preorder (ho.check a) x).mpr
        ⟨p,hp,(hD.at_iff ho p).mp (hd a ha D hD p' p q hpq' hpq ((hD.at_iff ho p').mpr hm))⟩

theorem groundIndexSystem.trace (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (ha : embeds A K) (x : GroundName P) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, (hf : groundPrefixStage P R T C w j Q S b F) →
      ∃ z : GroundName Q, ∀ {G : Set M} (hg : GroundGeneric P R G),
        let hq := hg.project ho.preorder hf.proj
        isSubset (hq.interpret hf.order.preorder z) (hq.embed hf.order A) ∧
        ∀ a, belongs a A → (belongs (hg.embed ho a) (hg.interpret ho.preorder x) ↔
          belongs (hq.embed hf.order a) (hq.interpret hf.order.preorder z)) := by
  obtain ⟨Y,W,hW,he⟩ := ground_function A (groundMemberValueF 0 1 2 3 4 5)
    ![P,R,t,x.val] (by
      intro a _
      simp only [realize_groundMemberValue]
      exact ground_member_value ho x.val a)
  simp only [realize_groundMemberValue] at he
  have hY : ∀ D, belongs D Y → groundRegular P R D := by
    intro D hD
    obtain ⟨a,ha',had⟩ := hW.2 D hD
    exact ((he a ha' D).mp had).regular ho
  obtain ⟨i,hi,he'⟩ := h.localize ht hh hr ho.preorder hc (hW.reverse.trans ha) hY
  refine ⟨i,hi,fun j hj hs Q S b F hf => hf.proj.trace ho hf.order A x ?_⟩
  intro a ha' D hD
  exact (he' j hj hs Q S b F hf D (hW.1.value ha' ((he a ha' D).mpr hD))).1

end Michael.Internal
