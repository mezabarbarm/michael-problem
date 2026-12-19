module

public import Michael.Ultra.GroundTreeReach

/-!
# Stability of the value at a stem

The nodes where a fixed value is unavoidable keep splitting. Two such
sets through the same node would give a common splitting set, hence a
decision on it. At a deciding node no other value is unavoidable.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T B W i y z s t : M}

theorem groundTreeReach.agree (h : groundTreeReach Ω U R T B W i y t)
    (h' : groundTreeLabel R T B W i z t) (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (hu : ultrafilterOn Ω U)
    (hd : groundDecisionRow R T B W i) : y = z := by
  obtain ⟨Q,hq,ht⟩ := h'
  obtain ⟨hqp,_,hqt⟩ := (hr.at_iff _ _).mp hq.1
  obtain ⟨_,hQ⟩ := (hp Q).mp hqp
  by_contra hn
  apply h
  exact ⟨Q,ht,hqt,fun u hu => (hQ.2 u hu).2.2.2,
    fun u hu' hlabel => hn (hlabel.unique ⟨Q,hq,hu'⟩ hp hr hu hd)⟩

theorem groundTreeReach.split (h : groundTreeReach Ω U R T B W i y t)
    (hT : groundUltraTree Ω w L U s T) (ht : belongs t T)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R) (hu : ultrafilterOn Ω U) :
    ∃ A, belongs A U ∧ ∀ e, belongs e A → ∃ u, groundUltraNext Ω t e u ∧ belongs u T ∧
      groundTreeReach Ω U R T B W i y u := by
  by_cases hlabel : groundTreeLabel R T B W i y t
  · obtain ⟨Q,hq,hqt⟩ := hlabel
    obtain ⟨hqp,_,hsub⟩ := (hr.at_iff _ _).mp hq.1
    obtain ⟨_,hQ⟩ := (hp Q).mp hqp
    obtain ⟨A,hA,he⟩ := (hQ.2 t hqt).2.2.2
    refine ⟨A,hA,fun e h => ?_⟩
    obtain ⟨u,hn,hqu⟩ := he e h
    exact ⟨u,hn,hsub _ hqu,groundTreeLabel.reach ⟨Q,hq,hqu⟩⟩
  let φ : Code 10 := exQ (groundUltraNextF 0 8 9 10 ⊓
    (belongsF 10 3 ⊓ groundTreeReachF 0 1 2 3 4 5 6 7 10))
  obtain ⟨A,hA⟩ := ground_separate Ω φ ![Ω,U,R,T,B,W,i,y,t]
  have ha (e : M) : belongs e A ↔ belongs e Ω ∧ ∃ u, groundUltraNext Ω t e u ∧
      belongs u T ∧ groundTreeReach Ω U R T B W i y u := by
    simp only [hA,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundUltraNext,realize_groundTreeReach]
    rfl
  obtain ⟨E,he,hau|heu⟩ := hu.decide A (fun e h => ((ha e).mp h).1)
  · exact ⟨A,hau,fun e h => ((ha e).mp h).2⟩
  exfalso
  apply h
  obtain ⟨D,hD⟩ := ground_separate T (sameF 9 8 ⊔ notQ (groundTreeReachF 0 1 2 3 4 5 6 7 9))
    ![Ω,U,R,T,B,W,i,y,t]
  have hd (u : M) : belongs u D ↔ belongs u T ∧ (u = t ∨ ¬groundTreeReach Ω U R T B W i y u) := by
    simp only [hD,notQ,BoundedFormula.realize_not,BoundedFormula.realize_sup,
      realize_same,realize_groundTreeReach]
    rfl
  refine ⟨D,(hd t).mpr ⟨ht,.inl rfl⟩,fun u h => ((hd u).mp h).1,?_,?_⟩
  · intro u hud
    rcases ((hd u).mp hud).2 with rfl|hbad
    · obtain ⟨F,hF,hf⟩ := (hT.2 u ht).2.2.2
      obtain ⟨X,hX,hx⟩ := hu.intersection F E hF heu
      refine ⟨X,hX,fun e h => ?_⟩
      obtain ⟨hef,hee⟩ := (hx e).mp h
      obtain ⟨v,hn,hvt⟩ := hf e hef
      obtain ⟨heΩ,hne⟩ := (he e).mp hee
      exact ⟨v,hn,(hd v).mpr ⟨hvt,.inr (fun hv => hne ((ha e).mpr ⟨heΩ,v,hn,hvt,hv⟩))⟩⟩
    · obtain ⟨H,huh,havoid⟩ := not_not.mp hbad
      exact (havoid.2.1 u huh).mono (fun v hv => (hd v).mpr
        ⟨havoid.1 v hv,.inr (fun hreach => hreach ⟨H,hv,havoid⟩)⟩)
  · intro u hud hu'
    rcases ((hd u).mp hud).2 with rfl|hbad
    · exact hlabel hu'
    · exact hbad hu'.reach

theorem groundTreeReach.unique (h : groundTreeReach Ω U R T B W i y t)
    (h' : groundTreeReach Ω U R T B W i z t) (hT : groundUltraTree Ω w L U s T)
    (ht : belongs t T) (hw : omegaSet w) (hu : ultrafilterOn Ω U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hrow : groundDecisionRow R T B W i) : y = z := by
  obtain ⟨H,hH⟩ := ground_separate T
    (groundTreeReachF 0 1 2 3 4 5 6 7 9 ⊓ groundTreeReachF 0 1 2 3 4 5 6 8 9) ![Ω,U,R,T,B,W,i,y,z]
  have hh (u : M) : belongs u H ↔ belongs u T ∧
      groundTreeReach Ω U R T B W i y u ∧ groundTreeReach Ω U R T B W i z u := by
    simp only [hH,BoundedFormula.realize_inf,realize_groundTreeReach]
    rfl
  have hs : groundSustained Ω U H := by
    intro u hu'
    obtain ⟨hut,hy,hz⟩ := (hh u).mp hu'
    obtain ⟨A,hA,ha⟩ := hy.split hT hut hp hr hu
    obtain ⟨D,hD,hd⟩ := hz.split hT hut hp hr hu
    obtain ⟨E,hE,he⟩ := hu.intersection A D hA hD
    refine ⟨E,hE,fun e he' => ?_⟩
    obtain ⟨hea,hed⟩ := (he e).mp he'
    obtain ⟨v,hn,hvt,hyv⟩ := ha e hea
    obtain ⟨v',hn',_,hzv⟩ := hd e hed
    obtain rfl := hn.unique hn'
    exact ⟨v,hn,(hh v).mpr ⟨hvt,hyv,hzv⟩⟩
  obtain ⟨u,a,huh,hlabel⟩ := hT.meet_label hw hp hr hrow (fun x hx => ((hh x).mp hx).1)
    hs ((hh t).mpr ⟨ht,h,h'⟩)
  obtain ⟨_,hy,hz⟩ := (hh u).mp huh
  exact (hy.agree hlabel hp hr hu hrow).trans (hz.agree hlabel hp hr hu hrow).symm

end Michael.Internal
