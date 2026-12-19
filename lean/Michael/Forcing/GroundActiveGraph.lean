module

public import Michael.Forcing.GroundOpEnumeration
public import Michael.Forcing.GroundModelZFC

/-!
# A named graph with a condition of activation for each label

The pair consisting of a checked label and the interpretation of its
assigned name occurs exactly when the assigned condition is generic.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R b S π A x y z : M}

def groundPayloadPair (P R b x y z : M) : Prop :=
  groundName P z ∧ ∃ a, checkedName P b x a ∧
    groundForces P R (pairCodeF (2 : Fin 3) 0 1) b ![a,y,z]

def groundPayloadPairF (P R b x y z : Fin n) : Code n :=
  groundNameF P z ⊓ exQ (checkedNameF P.castSucc b.castSucc x.castSucc (Fin.last n) ⊓
    groundForcesF (pairCodeF (2 : Fin 3) 0 1) P.castSucc R.castSucc b.castSucc
      ![Fin.last n,y.castSucc,z.castSucc])

theorem realize_groundPayloadPair (P R b x y z : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPayloadPairF P R b x y z).Realize a v ↔
      groundPayloadPair (v P) (v R) (v b) (v x) (v y) (v z) := by
  have e (t : M) : Fin.snoc v t ∘ ![Fin.last n,y.castSucc,z.castSucc] =
      ![t,v y,v z] := by
    funext i
    fin_cases i <;> simp
  simp only [groundPayloadPairF,groundPayloadPair,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundName,realize_checkedName,realize_groundForces,
    Fin.snoc_last,Fin.snoc_castSucc,e]

variable [M ⊨ ZFC.theory]

theorem groundPayloadPair.interpret (h : groundPayloadPair P R b x y z)
    (ho : forcingOrder P R b) (hy : groundName P y) {G : Set M} (hg : GroundGeneric P R G) :
    pairCode (hg.interpret ho.preorder ⟨z,h.1⟩) (hg.embed ho x)
      (hg.interpret ho.preorder ⟨y,hy⟩) := by
  obtain ⟨hz,a,ha,hf⟩ := h
  obtain rfl : a = (ho.check x).val := ha.unique (ho.checked x)
  let v : Fin 3 → GroundName P := ![ho.check x,⟨y,hy⟩,⟨z,hz⟩]
  have he : Subtype.val ∘ v = ![(ho.check x).val,y,z] := by funext j; fin_cases j <;> rfl
  have h := (hg.truth ho.preorder (pairCodeF (2 : Fin 3) 0 1) v).mpr
    ⟨b,hg.top_mem ho,by rw [he]; exact hf⟩
  rw [realize_pairCode] at h
  exact h

variable [Countable M]

theorem forcingOrder.payload_pair (ho : forcingOrder P R b) (x : M) (hy : groundName P y) :
    ∃ z, groundPayloadPair P R b x y z := by
  let v : Fin 2 → GroundName P := ![ho.check x,⟨y,hy⟩]
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1
    (pairCodeF 2 0 1) v (by
      intro G hg _
      let _ := hg.zfc ho
      simp only [realize_pairCode]
      exact pairCode_exists _ _)
  refine ⟨z.val,z.property,_,ho.checked x,?_⟩
  let v' : Fin 3 → GroundName P := Fin.snoc v z
  have he : Subtype.val ∘ v' = ![(ho.check x).val,y,z.val] := by funext j; fin_cases j <;> rfl
  rw [← he]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v').mpr
  intro G hg hb
  rw [show v' = Fin.snoc v z from rfl,Fin.comp_snoc]
  exact hz G hg hb

theorem forcingOrder.active_graph_entries (ho : forcingOrder P R b)
    (hπ : functionGraph π S P) (hA : functionOn A S)
    (hn : ∀ x y, graphAt A x y → groundName P y) :
    ∃ f : GroundName P, (∀ (G : Set M) (hg : GroundGeneric P R G) a,
      belongs a (hg.interpret ho.preorder f) → ∃ x y, pairCode a x y) ∧
    ∀ (G : Set M) (hg : GroundGeneric P R G) a y,
      graphAt (hg.interpret ho.preorder f) a y ↔ ∃ s p, graphAt π s p ∧ p ∈ G ∧
        a = hg.embed ho s ∧ ∃ z : GroundName P,
          graphAt A s z.val ∧ y = hg.interpret ho.preorder z := by
  obtain ⟨H,hH,he⟩ := ground_uniformize S
    (exQ (graphAtF 3 4 6 ⊓ groundPayloadPairF 0 1 2 4 6 5)) ![P,R,b,A] (by
      intro s hs
      obtain ⟨y,hy,_⟩ := hA.entry hs
      obtain ⟨z,hz⟩ := ho.payload_pair s (hn s y hy)
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundPayloadPair]
      exact ⟨z,y,hy,hz⟩)
  have h (s z : M) (hs : graphAt H s z) :
      ∃ y, graphAt A s y ∧ groundPayloadPair P R b s y z := by
    have e := he s z hs
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_groundPayloadPair] at e
    exact e
  obtain ⟨Y,hY,_⟩ := hH.range
  obtain ⟨U,hU,hYU⟩ := ground_name_pool (A := Y) (P := P) (by
    intro z hz
    obtain ⟨s,hs⟩ := (hY _).mp hz
    obtain ⟨_,_,hp⟩ := h s _ hs
    exact hp.1)
  obtain ⟨f,hf,he⟩ := ground_relation_name hU
    (exQ (graphAtF 0 4 2 ⊓ graphAtF 1 4 3)) ![H,π]
  have eq (z p : M) : graphAt f z p ↔ ∃ s, graphAt H s z ∧ graphAt π s p := by
    simp only [he,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    refine ⟨fun h => h.2.2,?_⟩
    rintro ⟨s,hs,hπs⟩
    exact ⟨hYU _ ((hY z).mpr ⟨s,hs⟩),hπ.value (hH.domain hs) hπs,s,hs,hπs⟩
  refine ⟨⟨f,hf⟩,?_,fun G hg a y => ?_⟩
  · intro G hg a ha
    obtain ⟨p,_,z,hz,rfl⟩ := (hg.belongs_iff_entry ho.preorder a ⟨f,hf⟩).mp ha
    obtain ⟨s,hs,_⟩ := (eq z p).mp hz
    obtain ⟨u,hu,hpair⟩ := h s z hs
    exact ⟨_,_,hpair.interpret ho (hn _ _ hu) hg⟩
  let _ := hg.zfc ho
  constructor
  · rintro ⟨d,hd,e⟩
    obtain ⟨p,hp,z,hz,ed⟩ := (hg.belongs_iff_entry ho.preorder d ⟨f,hf⟩).mp hd
    obtain ⟨s,hs,hπs⟩ := (eq z p).mp hz
    obtain ⟨u,hu,hpair⟩ := h s z hs
    rw [ed] at e
    obtain ⟨e₁,e₂⟩ := e.inj (hpair.interpret ho (hn _ _ hu) hg)
    exact ⟨s,p,hπs,hp,e₁,⟨u,hn _ _ hu⟩,hu,e₂⟩
  · rintro ⟨s,p,hπs,hp,rfl,u,hu,rfl⟩
    obtain ⟨z,hz,_⟩ := hH.entry (hA.domain hu)
    obtain ⟨u',hu',hpair⟩ := h s z hz
    obtain rfl := hA.single hu hu'
    refine ⟨_,?_,hpair.interpret ho u.property hg⟩
    exact (hg.belongs_iff_entry ho.preorder _ ⟨f,hf⟩).mpr
      ⟨p,hp,z,(eq z p).mpr ⟨s,hz,hπs⟩,rfl⟩

theorem forcingOrder.active_graph (ho : forcingOrder P R b)
    (hπ : functionGraph π S P) (hA : functionOn A S)
    (hn : ∀ x y, graphAt A x y → groundName P y) :
    ∃ f : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G) a y,
      graphAt (hg.interpret ho.preorder f) a y ↔ ∃ s p, graphAt π s p ∧ p ∈ G ∧
        a = hg.embed ho s ∧ ∃ z : GroundName P,
          graphAt A s z.val ∧ y = hg.interpret ho.preorder z := by
  obtain ⟨f,_,e⟩ := ho.active_graph_entries hπ hA hn
  exact ⟨f,e⟩

end Michael.Internal
