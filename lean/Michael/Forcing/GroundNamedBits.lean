module

public import Michael.Forcing.GroundBitNames
public import Michael.Forcing.GroundBitFamilyLocalization

/-! # Definable bit tables for internal families of names -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundNamedBits (P R t X x V : M) : Prop :=
  groundBits P R X V ∧ ∀ i A, graphAt V i A → groundMemberValue P R t x i A

def groundNamedBitsF (P R t X x V : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  groundBitsF P R X V ⊓ allQ (allQ (impQ (graphAtF (l V) i A)
    (groundMemberValueF (l P) (l R) (l t) (l x) i A)))

theorem realize_groundNamedBits (P R t X x V : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundNamedBitsF P R t X x V).Realize e v ↔
      groundNamedBits (v P) (v R) (v t) (v X) (v x) (v V) := by
  simp only [groundNamedBitsF,groundNamedBits,allQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundBits,realize_graphAt,realize_groundMemberValue,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t X V Y F : M}

theorem ground_named_bits (ho : forcingOrder P R t) (X x : M) :
    ∃ V, groundNamedBits P R t X x V := by
  obtain ⟨D,V,hV,he⟩ := ground_function X (groundMemberValueF 0 1 2 3 4 5)
    ![P,R,t,x] (by
      intro i _
      simp only [realize_groundMemberValue]
      exact ground_member_value ho x i)
  simp only [realize_groundMemberValue] at he
  have hf : functionOn V X := ⟨D,hV.1⟩
  have hd (i A : M) (hA : graphAt V i A) : groundMemberValue P R t x i A :=
    (he i (hf.domain hA) A).mp hA
  exact ⟨V,⟨hf,fun i A hA => (hd i A hA).regular ho⟩,hd⟩

theorem groundNamedBits.read {x : GroundName P} (h : groundNamedBits P R t X x.val V)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G)
    (hy : isSubset (hg.interpret ho.preorder x) (hg.embed ho X))
    {H : hg.Extension ho.preorder} (hH : ∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p) :
    groundReadBits (hg.embed ho X) H (hg.embed ho V) (hg.interpret ho.preorder x) := by
  intro u
  constructor
  · intro hu
    have hx := hy u hu
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho u X).mp hx
    obtain ⟨A,hA,_⟩ := h.1.1.entry hi
    obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder (ho.check i) x).mp hu
    exact ⟨hx,_,(hg.embed_graph ho V i A).mpr hA,_,(hH _).mpr ⟨p,hp,rfl⟩,
      (hg.embed_mem ho p A).mpr (((h.2 i A hA).at_iff ho p).mpr hm)⟩
  · rintro ⟨_,A,ha,r,hr,hrA⟩
    obtain ⟨i,B,hB,rfl,rfl⟩ := (hg.graph_embed_iff ho V u A).mp ha
    obtain ⟨p,hp,rfl⟩ := (hH r).mp hr
    exact (hg.interpret_mem ho.preorder (ho.check i) x).mpr
      ⟨p,hp,((h.2 i B hB).at_iff ho p).mp ((hg.embed_mem ho p B).mp hrA)⟩

theorem forcingOrder.named_bit_family (ho : forcingOrder P R t) (hF : functionOn F Y) (X : M) :
    ∃ A, functionOn A Y ∧ ∀ i V, graphAt A i V →
      ∃ x, graphAt F i x ∧ groundNamedBits P R t X x V := by
  obtain ⟨A,hA,he⟩ := ground_uniformize Y
    (exQ (graphAtF 4 5 7 ⊓ groundNamedBitsF 0 1 2 3 7 6)) ![P,R,t,X,F] (by
      intro i hi
      obtain ⟨x,hx,_⟩ := hF.entry hi
      obtain ⟨V,hV⟩ := ground_named_bits ho X x
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundNamedBits]
      exact ⟨V,x,hx,hV⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundNamedBits] at he
  exact ⟨A,hA,he⟩

theorem groundIndexSystem.named_bits_localize {w B K κ I C T : M}
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : forcingOrder P R t) (hc : groundChainBound P R K)
    (hX : embeds X K) (hY : embeds Y K) (hF : functionOn F Y) :
    ∃ A i, functionOn A Y ∧ belongs i κ ∧ ∀ a V, graphAt A a V →
      groundAtBits P i V ∧ ∃ x, graphAt F a x ∧ groundNamedBits P R t X x V := by
  obtain ⟨A,hA,he⟩ := ho.named_bit_family hF X
  obtain ⟨D,hD,_⟩ := hA.range
  have hd : ∀ V, belongs V D → groundBits P R X V := by
    intro V hV
    obtain ⟨a,ha⟩ := (hD V).mp hV
    exact (he a V ha).choose_spec.2.1
  obtain ⟨i,hi,hlocal⟩ := h.bit_family_localize ht hh hr ho.preorder hc hX
    ((hA.onto hD).reverse.trans hY) hd
  exact ⟨A,i,hA,hi,fun a V ha => ⟨hlocal V ((hD V).mpr ⟨a,ha⟩),he a V ha⟩⟩

end Michael.Internal
