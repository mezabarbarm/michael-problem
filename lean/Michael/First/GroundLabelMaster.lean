module

public import Michael.First.GroundLabelFusion

/-!
# Master conditions for the first internal order

The limit only needs the conditions reachable from the chosen initial
state. Their traces on the dense sets are predense below that limit.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelDepth (w A d X F x P i : M) : Prop :=
  ∃ y Q v V U, groundLabelReach F x y ∧ groundLabelTag y Q v i ∧ groundLabelCone w X F y V ∧
    groundLabelCondition w A d X U ∧ isSubset U P ∧ isSubset U V

def groundLabelDepthF (w A d X F x P i : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (exQ (groundLabelReachF (l5 F) (l5 x) (l4 (Fin.last n)) ⊓ (groundLabelTagF
    (l4 (Fin.last n)) (l3 (Fin.last (n+1))) (Fin.last (n+2)).castSucc.castSucc (l5 i) ⊓
    (groundLabelConeF (l5 w) (l5 X) (l5 F) (l4 (Fin.last n)) (Fin.last (n+3)).castSucc ⊓
    (groundLabelConditionF (l5 w) (l5 A) (l5 d) (l5 X) (Fin.last (n+4)) ⊓ (isSubsetF (Fin.last
    (n+4)) (l5 P) ⊓ isSubsetF (Fin.last (n+4)) (Fin.last (n+3)).castSucc)))))))))

theorem realize_groundLabelDepth (w A d X F x P i : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelDepthF w A d X F x P i).Realize env vec ↔ groundLabelDepth (vec w) (vec A) (vec d)
      (vec X) (vec F) (vec x) (vec P) (vec i) := by
  simp only [groundLabelDepthF, groundLabelDepth, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelReach, realize_groundLabelTag,
    realize_groundLabelCone, realize_groundLabelCondition, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w A d X D R H E S J L F P Q V G v x i e U : M}

/-- Predensity at each natural depth as computed inside the model. -/
theorem groundLabelRun.depth (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (ht : groundLabelTag x P v e) (he : isEmptySet e)
    (hq : groundLabelCone w X F x Q) (hv : groundLabelCondition w A d X V)
    (hvq : isSubset V Q) (hi : belongs i w) : groundLabelDepth w A d X F x V i := by
  have ind := ground_omega_induction h.space.1 (groundLabelDepthF 0 1 2 3 4 5 6 7)
    ![w,A,d,X,F,x,V]
  simp only [realize_groundLabelDepth] at ind
  apply ind _ _ i hi
  · intro j hj
    obtain rfl := he.unique hj
    exact ⟨x,P,v,Q,V,.refl _ _,ht,hq,hv,fun _ h => h,hvq⟩
  · intro j _ ih k hk
    obtain ⟨y,B,t,T,Z,hr,hy,hT,hZ,hzv,hzt⟩ := ih
    obtain ⟨a,z,W,U,ha,hw,hu,huz,huw⟩ := h.child (hr S hx h.forward) hT hZ hzt
    obtain ⟨Q,t',l,_,hz,hl,_⟩ := h.edge hy ha
    obtain rfl := hk.unique hl
    exact ⟨z,Q,t',W,U,hr.trans ha.reach,hz,hw,hu,fun p hp => hzv p (huz p hp),huw⟩

/-- Only conditions appearing at reachable states must belong to U. -/
theorem groundLabelRun.master (h : groundLabelRun w A d X D H E S J L F)
    (hr : groundInclusionOrder D R) (hx : belongs x S)
    (ht : groundLabelTag x P v e) (he : isEmptySet e) (hq : groundLabelCone w X F x Q)
    (hU : ∀ y B t i, groundLabelReach F x y → groundLabelTag y B t i → belongs B U) :
    groundMaster R U E Q := by
  intro G hg V hv
  obtain ⟨hvd,_,hvq⟩ := (hr.at_iff _ _).mp hv
  obtain ⟨i,hi,hiG⟩ := h.dense.2 G hg
  obtain ⟨y,B,t,T,Z,hxy,hy,hT,hZ,hzv,hzt⟩ := h.depth hx ht he hq
    ((h.carrier _).mp hvd) hvq hi
  obtain ⟨_,z,W,U',ha,hw,hu,huz,huw⟩ := h.child (hxy S hx h.forward) hT hZ hzt
  obtain ⟨B',t',_,G',hz,_,hg',_,hb',_⟩ := h.edge hy ha
  obtain rfl := h.dense.1.single hi hiG hg'
  have hxz := hxy.trans ha.reach
  have hzs := hxz S hx h.forward
  have hub := h.cone_below hzs hz hw
  have hud := (h.carrier U').mpr hu
  exact ⟨B',hU _ _ _ _ hxz hz,hb',U',
    (hr.at_iff _ _).mpr ⟨hud,hvd,fun a ha => hzv a (huz a ha)⟩,
    (hr.at_iff _ _).mpr ⟨hud,(h.states.info hzs hz).1,fun a ha => hub a (huw a ha)⟩⟩

theorem groundLabelRun.root (h : groundLabelRun w A d X D H E S J L F)
    (hp : belongs P D) (hh : belongs P H) :
    ∃ x e, belongs x S ∧ isEmptySet e ∧ groundLabelTag x P e e := by
  obtain ⟨e,he,he'⟩ := h.space.1.1.1
  obtain ⟨x,hx⟩ := ground_label_tag P e e
  exact ⟨x,e,(h.states _).mpr ⟨P,e,e,hx,hp,hh,.empty h.space.1 he',he⟩,he',hx⟩

theorem groundLabelClosedUnder.master (h : groundLabelOrder w A d X D R)
    (hc : groundLabelClosedUnder w A d X D H E) (he : embeds E w)
    (hp : belongs P D) (hh : belongs P H) :
    ∃ Q, graphAt R Q P ∧ groundMaster R H E Q := by
  by_cases hn : ∃ G, belongs G E
  · obtain ⟨G,hg⟩ := hn
    obtain ⟨S,J,L,F,hf⟩ := hc.run h he hg
    obtain ⟨x,e,hx,he',ht⟩ := hf.root hp hh
    obtain ⟨Q,hq⟩ := hf.cone hx
    exact ⟨Q,(h.2.2.at_iff Q P).mpr
      ⟨(h.2.1 Q).mpr (hf.condition hx hq),hp,hf.cone_below hx ht hq⟩,
      hf.master h.2.2 hx ht he' hq fun _ _ _ _ hy htag =>
        (hf.states.info (hy S hx hf.forward) htag).2.1⟩
  · exact ⟨P,h.order.1 _ hp,fun G hg => (hn ⟨G,hg⟩).elim⟩

end Michael.Internal
