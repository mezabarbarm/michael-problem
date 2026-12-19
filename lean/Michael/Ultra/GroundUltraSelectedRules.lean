module

public import Michael.Ultra.GroundUltraGenericSelected
public import Michael.Forcing.GroundFunctionDecisions
public import Michael.Forcing.GroundRelativeLaverClip
public import Michael.Forcing.GroundRelativeLaverProjection

/-! # A single condition certifies all bounds on the selector

The relation assigning each ground tree its stem is checked, not
recomputed in the extension. This makes the verification of the row
bound applicable to generics other than the given one. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t S : M} {G : Set M}

def groundUltraSelectedRules (D P S J : M) : Prop :=
  ∀ i V, graphAt D i V →
    (∀ j, isSuccessor i j → embeds V j) ∧
    ∀ T, belongs T P → belongs T J →
      ∀ s e m A, graphAt S T s → graphAt s i e → pairCode e m A → isSubset V A

def groundUltraSelectedRulesF : Code 4 :=
  allQ <| allQ <| impQ (graphAtF 0 4 5) <|
    (allQ <| impQ (isSuccessorF 4 6) (embedsF 5 6)) ⊓
    (allQ <| impQ (belongsF 6 1) <| impQ (belongsF 6 3) <|
      allQ <| allQ <| allQ <| allQ <| impQ (graphAtF 2 6 7) <|
        impQ (graphAtF 7 4 8) <| impQ (pairCodeF 8 9 10) (isSubsetF 5 10))

omit [M ⊨ ZFC.theory] in
theorem realize_groundUltraSelectedRules (e : Empty → M) (v : Fin 4 → M) :
    groundUltraSelectedRulesF.Realize e v ↔ groundUltraSelectedRules (v 0) (v 1) (v 2) (v 3) := by
  simp only [groundUltraSelectedRulesF,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_isSuccessor,
    realize_embeds,realize_belongs,realize_graphAt,realize_pairCode,realize_isSubset]
  rfl

namespace GroundGeneric
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {z E H D : hg.Extension ho.preorder}

theorem ultraBranch.selected_rules (hz : hg.ultraBranch ho w Ω L U z)
    (hc : groundUltraChain (hg.embed ho w) z E H) (hD : functionOn D (hg.embed ho w))
    (hsub : ∀ i V A, graphAt D i V → graphAt E i A → isSubset V A)
    (hwidth : ∀ i V j, graphAt D i V → isSuccessor i j → embeds V j)
    (hst : ∀ T s, graphAt S T s → groundUltraTree Ω w L U s T)
    {J : GroundName P} (hJ : ∀ T, belongs (hg.embed ho T) (hg.interpret ho.preorder J) ↔ T ∈ G) :
    groundUltraSelectedRules D (hg.embed ho P) (hg.embed ho S) (hg.interpret ho.preorder J) := by
  let _ := hg.zfc ho
  intro i V hi
  refine ⟨fun j hj => hwidth i V j hi hj,?_⟩
  intro T _ hT s e m A hs he hp
  obtain ⟨T,s,hs0,rfl,rfl⟩ := (hg.graph_embed_iff ho S T s).mp hs
  obtain ⟨i,e,he0,rfl,rfl⟩ := (hg.graph_embed_iff ho s i e).mp he
  have hez := (hz.reads _ _).mpr ⟨i,e,⟨T,(hJ _).mp hT,s,hst T s hs0,he0⟩,rfl,rfl⟩
  obtain ⟨B,hB,_⟩ := hc.rows.entry (hD.domain hi)
  obtain ⟨k,_,hk,_⟩ := hc.lengths.2 _ (hD.domain hi)
  obtain rfl := (hp.inj (hc.pairing _ _ _ _ hez hB hk).1).2
  exact hsub _ _ _ hi hB

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem selected_rules_iff (f J : GroundName P) (S : M) :
    groundUltraSelectedRules (hg.interpret ho.preorder f) (hg.embed ho P) (hg.embed ho S)
      (hg.interpret ho.preorder J) ↔
    ∃ T ∈ G, groundForces P R groundUltraSelectedRulesF T
      ![f.val,(ho.check P).val,(ho.check S).val,J.val] := by
  let v : Fin 4 → GroundName P := ![f,ho.check P,ho.check S,J]
  have he : Subtype.val ∘ v = ![f.val,(ho.check P).val,(ho.check S).val,J.val] := by
    funext j
    fin_cases j <;> rfl
  have h := hg.truth ho.preorder groundUltraSelectedRulesF v
  rw [realize_groundUltraSelectedRules,he] at h
  exact h

end GroundGeneric
end Michael.Internal
