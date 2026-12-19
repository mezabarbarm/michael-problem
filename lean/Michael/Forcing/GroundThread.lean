module

public import Michael.Forcing.GroundHistoryParameters
public import Michael.Forcing.GroundMaximum

/-!
# Coherent selections for the limit step of the master construction

A condition in the shorter iteration can decide one member of a
prescribed family of longer conditions. The selection is persistent,
and decisions agree whenever their conditions are compatible.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R S L π W F E U p a x b y : M}

def groundThread (P R π W F : M) : Prop :=
  (∀ z, belongs z F → ∃ a, belongs a P ∧ ∃ x, belongs x W ∧ pairCode z a x) ∧
  (∀ a x, graphAt F a x → ∃ c, graphAt π x c ∧ graphAt R a c) ∧
  (∀ a x b, graphAt F a x → graphAt R b a → graphAt F b x) ∧
  (∀ a x b y, graphAt F a x → graphAt F b y → groundCompatible R a b → x = y) ∧
  (∀ a x c, belongs x W → graphAt π x c → groundCompatible R a c →
    ∃ b y, graphAt R b a ∧ graphAt F b y)

def groundThreadBody : Code 5 :=
  allQ (impQ (belongsF 5 4) (exQ (belongsF 6 0 ⊓ exQ (belongsF 7 3 ⊓ pairCodeF 5 6 7)))) ⊓
  (allQ (allQ (impQ (graphAtF 4 5 6) (exQ (graphAtF 2 6 7 ⊓ graphAtF 1 5 7)))) ⊓
  (allQ (allQ (allQ (impQ (graphAtF 4 5 6) (impQ (graphAtF 1 7 5) (graphAtF 4 7 6))))) ⊓
  (allQ (allQ (allQ (allQ (impQ (graphAtF 4 5 6) (impQ (graphAtF 4 7 8)
    (impQ (groundCompatibleF 1 5 7) (sameF 6 8))))))) ⊓
  allQ (allQ (allQ (impQ (belongsF 6 3) (impQ (graphAtF 2 6 7)
    (impQ (groundCompatibleF 1 5 7) (exQ (exQ (graphAtF 1 8 5 ⊓ graphAtF 4 8 9)))))))))))

def groundThreadF (P R π W F : Fin n) : Code n :=
  groundReindex groundThreadBody ![P,R,π,W,F]

theorem realize_groundThread (P R π W F : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundThreadF P R π W F).Realize e v ↔
      groundThread (v P) (v R) (v π) (v W) (v F) := by
  simp only [groundThreadF,realize_groundReindex,groundThreadBody,groundThread,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_pairCode,realize_graphAt,
    realize_groundCompatible,realize_same]
  rfl

def groundThreadTest (P R F E : M) : Prop :=
  ∀ a, belongs a E ↔ belongs a P ∧
    ((∃ x, graphAt F a x) ∨ ¬∃ b y, graphAt F b y ∧ groundCompatible R a b)

def groundThreadTestF (P R F E : Fin n) : Code n := groundReindex
  (allQ (iffQ (belongsF 4 3) (belongsF 4 0 ⊓
    (exQ (graphAtF 2 4 5) ⊔ notQ (exQ (exQ (graphAtF 2 5 6 ⊓ groundCompatibleF 1 4 5)))))))
  ![P,R,F,E]

theorem realize_groundThreadTest (P R F E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundThreadTestF P R F E).Realize e v ↔
      groundThreadTest (v P) (v R) (v F) (v E) := by
  simp only [groundThreadTestF,realize_groundReindex,groundThreadTest,allQ,iffQ,exQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_belongs,realize_graphAt,realize_groundCompatible]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_thread (ho : preorderOn P R) (hπ : functionGraph π S P) (hw : isSubset W S) :
    ∃ F, groundThread P R π W F := by
  obtain ⟨D,hD,_⟩ := ground_graph_image hπ hw
  obtain ⟨H,hH,hv⟩ := ground_uniformize D (belongsF 3 0 ⊓ graphAtF 1 3 2) ![W,π] (by
    intro c hc
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    exact (hD c).mp hc)
  have hv' (c x) (h : graphAt H c x) : belongs x W ∧ graphAt π x c := by
    have h' := hv c x h
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h'
    exact h'
  obtain ⟨B,hB⟩ := ground_wellOrder D
  obtain ⟨F,hF⟩ := ground_graph P W (exQ (groundSelectsF 0 1 2 4 6 ⊓ graphAtF 3 6 5)) ![R,D,B,H]
  have hz (z) : belongs z F ↔ ∃ a, belongs a P ∧ ∃ x, belongs x W ∧
      (∃ c, groundSelects R D B a c ∧ graphAt H c x) ∧ pairCode z a x := by
    simp only [hF,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundSelects,realize_graphAt]
    rfl
  have eq (a x) : graphAt F a x ↔ ∃ c, groundSelects R D B a c ∧ graphAt H c x := by
    obtain ⟨z,e⟩ := pairCode_exists a x
    rw [graphAt_iff e,hz]
    constructor
    · rintro ⟨a',_,x',_,h,e'⟩
      obtain ⟨rfl,rfl⟩ := e.inj e'
      exact h
    · rintro ⟨c,hc,hx⟩
      exact ⟨a,(ho.2.1 _ _ hc.2.1).1,x,(hv' _ _ hx).1,⟨c,hc,hx⟩,e⟩
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro z he
    obtain ⟨a,ha,x,hx,_,h⟩ := (hz z).mp he
    exact ⟨a,ha,x,hx,h⟩
  · intro a x h
    obtain ⟨c,hc,hx⟩ := (eq a x).mp h
    exact ⟨c,(hv' _ _ hx).2,hc.2.1⟩
  · intro a x b h hba
    obtain ⟨c,hc,hx⟩ := (eq a x).mp h
    refine (eq b x).mpr ⟨c,⟨hc.1,ho.2.2 _ _ _ hba hc.2.1,?_⟩,hx⟩
    rintro j hj ⟨s,hsb,hsj⟩
    exact hc.2.2 j hj ⟨s,ho.2.2 _ _ _ hsb hba,hsj⟩
  · intro a x b y h h' hab
    obtain ⟨c,hc,hx⟩ := (eq a x).mp h
    obtain ⟨d,hd,hy⟩ := (eq b y).mp h'
    obtain rfl := hc.agree hd ho hB hab
    exact hH.single hx hy
  · intro a x c hx hxc hac
    obtain ⟨b,hba,d,hd⟩ := groundSelects.refine ho hB ⟨c,(hD c).mpr ⟨x,hx,hxc⟩,hac⟩
    obtain ⟨y,hy,_⟩ := hH.entry hd.1
    exact ⟨b,y,hba,(eq b y).mpr ⟨d,hd,hy⟩⟩

namespace groundThread
variable (h : groundThread P R π W F)
include h

theorem entry (he : graphAt F a x) : belongs a P ∧ belongs x W := by
  obtain ⟨z,e⟩ := pairCode_exists a x
  obtain ⟨b,hb,y,hy,e'⟩ := h.1 z ((graphAt_iff e F).mp he)
  obtain ⟨rfl,rfl⟩ := e.inj e'
  exact ⟨hb,hy⟩

omit [M ⊨ ZFC.theory] in
theorem decides (hp : groundProjectedPredense R π W p) (ha : graphAt R a p) :
    ∃ b y, graphAt R b a ∧ graphAt F b y := by
  obtain ⟨x,hx,c,hc,hac⟩ := hp a ha
  exact h.2.2.2.2 a x c hx hc hac

theorem test (ho : preorderOn P R) : ∃ E, groundThreadTest P R F E ∧ groundDense P R E := by
  obtain ⟨E,hE⟩ := ground_separate P
    (exQ (graphAtF 0 2 3) ⊔ notQ (exQ (exQ (graphAtF 0 3 4 ⊓ groundCompatibleF 1 2 3)))) ![F,R]
  have he : groundThreadTest P R F E := by
    intro a
    simp only [hE,notQ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_sup,BoundedFormula.realize_inf,realize_graphAt,realize_groundCompatible]
    rfl
  refine ⟨E,he,fun _ hz => ((he _).mp hz).1,?_⟩
  intro a ha
  by_cases hd : ∃ b y, graphAt F b y ∧ groundCompatible R a b
  · obtain ⟨b,y,hy,c,hca,hcb⟩ := hd
    exact ⟨c,(he c).mpr ⟨(ho.2.1 _ _ hca).1,.inl ⟨y,h.2.2.1 _ _ _ hy hcb⟩⟩,hca⟩
  · exact ⟨a,(he a).mpr ⟨ha,.inr hd⟩,ho.1 _ ha⟩

end groundThread
end Michael.Internal
