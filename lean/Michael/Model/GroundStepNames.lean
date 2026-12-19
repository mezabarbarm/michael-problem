module

public import Michael.Model.GroundSumChoice
public import Michael.Forcing.GroundSmallName
public import Michael.Forcing.GroundRegularIteration

/-!
# Bounded names of the chosen lottery in every prefix

Use the internal maximum principle three times and replace the carrier
by a name with few children. The formula about the carrier is preserved
by forced equality. The size test is made in the intermediate structure.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b K Q Z m κ L ω : M}

theorem forcingOrder.proposed (ho : forcingOrder P R b) (hK : ∃ a, belongs a K) :
    ∃ Q Z m, groundName P Q ∧ groundName P Z ∧ groundName P m ∧
      groundForces P R groundProposedF b ![(ho.check K).val,Q,Z,m] := by
  have hb := ho.2.2.2.1
  have h := ho.forces_of_models hb groundSumChoiceSentence
    (fun N _ hn => @ground_sum_choice_sentence N _ hn)
  let k := (ho.check K).val
  have hk : groundName P k := (ho.check K).property
  have hex : groundForces P R (exQ (belongsF (1 : Fin 2) 0)) b (Fin.snoc default k) := by
    obtain ⟨a,ha⟩ := hK
    apply groundForces_ex_iff.mpr
    refine ⟨hb,fun p hp _ => ⟨p,hp,ho.1 p hp,_,(ho.check a).property,?_⟩⟩
    exact (checkedName.mem_iff ho hp (ho.checked a) (ho.checked K)).mpr ha
  have hq : groundForces P R groundProposedF.ex.ex.ex b (Fin.snoc default k) :=
    (h.2 k hk).2 b hb (ho.1 b hb) hex
  obtain ⟨Q,hQ,hz⟩ := hq.maximum ho.preorder (by intro j; fin_cases j; exact hk)
  obtain ⟨Z,hZ,hm⟩ := hz.maximum ho.preorder (by
    intro j
    fin_cases j
    · exact hk
    · exact hQ)
  obtain ⟨m,hM,he⟩ := hm.maximum ho.preorder (by
    intro j
    fin_cases j
    · exact hk
    · exact hQ
    · exact hZ)
  have hv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) k) Q) Z) m =
      ![k,Q,Z,m] := by funext j; fin_cases j <;> rfl
  rw [hv] at he
  exact ⟨Q,Z,m,hQ,hZ,hM,he⟩

theorem forcingOrder.small_proposed (ho : forcingOrder P R b) (hK : ∃ a, belongs a K) :
    ∃ Q Z m J, groundForces P R groundProposedF b ![(ho.check K).val,Q,Z,m] ∧
      groundRegularOrder P R Q Z m ∧ groundChildren J Q ∧ embeds J K := by
  obtain ⟨Q,Z,m,hQ,hZ,hm,h⟩ := ho.proposed hK
  have hb := ho.2.2.2.1
  have ha := (groundForces_inf_iff ho.preorder hb).mp h
  have he := ((groundForces_inf_iff ho.preorder hb).mp ha.2).1
  have horder : groundRegularOrder P R Q Z m := by
    refine ⟨hQ,hZ,hm,fun p hp => ?_⟩
    exact ha.1.strengthen ho.preorder (ho.2.2.2.2 p hp)
  have hsize : groundForces P R (embedsF (0 : Fin 2) 1) b ![Q,(ho.check K).val] := he
  obtain ⟨Q',J,hQ',heq,hj,hjK⟩ := horder.small_name ho hsize
  refine ⟨Q',Z,m,J,?_,hQ',hj,hjK⟩
  apply groundForces.transport ho.preorder hb h
  · intro j
    fin_cases j
    · exact (ho.check K).property
    · exact hQ
    · exact hZ
    · exact hm
  · intro j
    fin_cases j
    · exact (ho.check K).property
    · exact hQ'.1
    · exact hZ
    · exact hm
  · intro j
    fin_cases j
    · exact groundForceEq.refl ho.preorder hb (ho.check K).property
    · exact heq.symm
    · exact groundForceEq.refl ho.preorder hb hZ
    · exact groundForceEq.refl ho.preorder hb hm

end Michael.Internal
