module

public import Michael.Ultra.GroundFullUltrafilter

/-! # Extracting a subtree from a set closed under splitting -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w L s t S T H e v : M}

def groundSustained (Ω U H : M) : Prop :=
  ∀ t, belongs t H → groundUltraSplit Ω U H t

def groundSustainedF (Ω U H : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) H.castSucc)
    (groundUltraSplitF Ω.castSucc U.castSucc H.castSucc (Fin.last n)))

theorem realize_groundSustained (Ω U H : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundSustainedF Ω U H).Realize e z ↔ groundSustained (z Ω) (z U) (z H) := by
  simp only [groundSustainedF,groundSustained,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_groundUltraSplit,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraSplit.mono (h : groundUltraSplit Ω U H s) (hs : isSubset H T) :
    groundUltraSplit Ω U T s := by
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A,ha,fun e he => ?_⟩
  obtain ⟨t,ht,h⟩ := hA e he
  exact ⟨t,ht,hs _ h⟩

variable [M ⊨ ZFC.theory]

theorem groundUltraNext.prefix_cases (hn : groundUltraNext Ω s e t)
    (hw : omegaSet w) (hv : groundFiniteSequence v Ω w) (hvt : isSubset v t) :
    isSubset v s ∨ v = t := by
  obtain ⟨i,j,hs,hj,ht,hst,_⟩ := hn
  obtain ⟨k,hk,hv⟩ := hv
  have htv : groundRestriction v t k := ⟨⟨Ω,hv⟩,hvt⟩
  have hts : groundRestriction s t i := ⟨⟨Ω,hs⟩,hst⟩
  have hft : functionOn t j := ⟨Ω,ht⟩
  by_cases h : belongs i k
  · have hsub : isSubset j k := by
      intro x hx
      rcases (hj x).mp hx with hx|rfl
      · exact (hw.member_ordinal hk).1 i h x hx
      · exact h
    have h' := (show groundRestriction t t j from ⟨hft,fun _ => id⟩).nested htv hft hsub
    exact .inr (extensionality fun x => ⟨hvt x,h'.2 x⟩)
  · left
    apply (htv.nested hts hft _).2
    intro x hx
    obtain ⟨a,_,ha,_⟩ := hv.2 x hx
    exact ((hj x).mp (hft.domain (ha.mono hvt))).resolve_right (fun he => h (he ▸ hx))

theorem groundUltraTree.core (ht : groundUltraTree Ω w L U s T) (hw : omegaSet w)
    (hh : isSubset H T) (hs : groundSustained Ω U H) (hv : belongs v H) :
    ∃ S, groundUltraTree Ω w L U v S ∧ isSubset S H := by
  let φ : Code 4 := isSubsetF 0 3 ⊓ allQ (impQ (belongsF 4 1)
    (impQ (isSubsetF 0 4) (impQ (isSubsetF 4 3) (belongsF 4 2))))
  obtain ⟨D,hD⟩ := ground_separate T φ ![v,T,H]
  have hd (t : M) : belongs t D ↔ belongs t T ∧ isSubset v t ∧
      ∀ u, belongs u T → isSubset v u → isSubset u t → belongs u H := by
    simp only [hD,φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_isSubset,realize_belongs]
    rfl
  have hsub : isSubset D H := by
    intro t ht
    obtain ⟨h,hv,h⟩ := (hd t).mp ht
    exact h t ((hd t).mp ht).1 hv (fun _ => id)
  refine ⟨D,⟨(hd v).mpr ⟨hh v hv,fun _ => id,?_⟩,?_⟩,hsub⟩
  · intro u _ hvu huv
    exact (extensionality (fun x => ⟨huv x,hvu x⟩) : u = v).symm ▸ hv
  intro t htd
  obtain ⟨htt,hvt,hpath⟩ := (hd t).mp htd
  obtain ⟨_,hword,hclosed,_⟩ := ht.2 t htt
  refine ⟨hvt,hword,?_,?_⟩
  · intro u hu hvu hut
    exact (hd u).mpr ⟨hclosed u hu (fun x hx => hvu x ((ht.2 v (hh _ hv)).1 x hx)) hut,
      hvu,fun z hz hvz hzu => hpath z hz hvz (fun x hx => hut x (hzu x hx))⟩
  obtain ⟨A,hA,he⟩ := hs t (hsub t htd)
  refine ⟨A,hA,fun e he' => ?_⟩
  obtain ⟨u,hn,hu⟩ := he e he'
  refine ⟨u,hn,(hd u).mpr ⟨hh u hu,fun x hx => hn.subset x (hvt x hx),?_⟩⟩
  intro z hz hvz hzu
  rcases hn.prefix_cases hw (ht.2 z hz).2.1.1 hzu with h|rfl
  · exact hpath z hz hvz h
  · exact hu

/-- Finite intersections can be taken before imposing prefix closure. -/
theorem groundSustained.intersection {A : M} (hw : omegaSet w) (hu : ultrafilterOn Ω U)
    (ha : groundFinite A w) (hs : ∀ H, belongs H A → groundSustained Ω U H)
    (hT : groundSustained Ω U T) (hd : groundIntersection S T A) :
    groundSustained Ω U S := by
  intro t ht
  obtain ⟨ht',hmem⟩ := (hd t).mp ht
  let φ : Code 5 := belongsF 4 0 ⊓ allQ (impQ (belongsF 5 4)
    (exQ (groundUltraNextF 1 2 5 6 ⊓ belongsF 6 3)))
  obtain ⟨F,hF,hF'⟩ := ground_uniformize A φ ![U,Ω,t] (by
    intro H hH
    simp only [φ,allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_groundUltraNext]
    exact hs H hH t (hmem H hH))
  simp only [φ,allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_groundUltraNext] at hF'
  obtain ⟨B,hB,_⟩ := hF.range
  obtain ⟨D,hD,hD'⟩ := hu.finite_intersection hw (ha.image (hF.onto hB)) (by
    intro X hx
    obtain ⟨H,hx⟩ := (hB X).mp hx
    exact (hF' H X hx).1)
  obtain ⟨E,hE,hE'⟩ := hT t ht'
  obtain ⟨X,hX,hX'⟩ := hu.intersection D E hD hE
  refine ⟨X,hX,fun e he => ?_⟩
  obtain ⟨hed,hee⟩ := (hX' e).mp he
  obtain ⟨u,hn,hut⟩ := hE' e hee
  refine ⟨u,hn,(hd u).mpr ⟨hut,?_⟩⟩
  intro H hH
  obtain ⟨Z,hz,_⟩ := hF.entry hH
  obtain ⟨u',hn',hu'⟩ := (hF' H Z hz).2 e
    (((hD' e).mp hed).2 Z ((hB Z).mpr ⟨H,hz⟩))
  exact (hn.unique hn').symm ▸ hu'

end Michael.Internal
