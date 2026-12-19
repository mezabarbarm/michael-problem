module

public import Michael.Ultra.GroundUltraGenericBranch

/-! # Pruning above the stem and eventual membership in every old large set -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {A : M} {n : ℕ}
def groundUltraAfter (i A u : M) : Prop :=
  ∀ j e, ¬belongs j i → graphAt u j e → belongs e A

def groundUltraAfterF (i A u : Fin n) : Code n :=
  let j := (Fin.last n).castSucc
  let e := Fin.last (n+1)
  allQ (allQ (impQ (notQ (belongsF j i.castSucc.castSucc))
    (impQ (graphAtF u.castSucc.castSucc j e) (belongsF e A.castSucc.castSucc))))

omit [M ⊨ ZFC.theory] in
theorem realize_groundUltraAfter (i A u : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraAfterF i A u).Realize a v ↔ groundUltraAfter (v i) (v A) (v u) := by
  simp only [groundUltraAfterF,groundUltraAfter,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraTree.prune_large (hT : groundUltraTree Ω w L U s T)
    (hU : ultrafilterOn Ω U) (hA : belongs A U) :
    ∃ D, groundUltraTree Ω w L U s D ∧ isSubset D T ∧
      ∃ n, belongs n w ∧ ∀ u, belongs u D → groundUltraAfter n A u := by
  obtain ⟨n,hn,hns⟩ := (hT.2 s hT.1).2.1.1
  obtain ⟨D,hD⟩ := ground_separate T (groundUltraAfterF 0 1 2) ![n,A]
  simp only [realize_groundUltraAfter] at hD
  have hd (u : M) : belongs u D ↔ belongs u T ∧ groundUltraAfter n A u := hD u
  refine ⟨D,⟨(hd s).mpr ⟨hT.1,fun j _ hj hje =>
    (hj ((show functionOn s n from ⟨_,hns⟩).domain hje)).elim⟩,?_⟩,
    fun u hu => ((hd u).mp hu).1,n,hn,fun u hu => ((hd u).mp hu).2⟩
  intro u hu
  obtain ⟨hut,hua⟩ := (hd u).mp hu
  obtain ⟨hs,hw,hc,B,hB,hbe⟩ := hT.2 u hut
  refine ⟨hs,hw,fun v hv hsv hvu => (hd v).mpr ⟨hc v hv hsv hvu,
    fun j e hj he => hua j e hj (he.mono hvu)⟩,?_⟩
  obtain ⟨C,hC,hc⟩ := hU.intersection B A hB hA
  refine ⟨C,hC,?_⟩
  intro e he
  obtain ⟨heb,hea⟩ := (hc e).mp he
  obtain ⟨v,hv,hvt⟩ := hbe e heb
  refine ⟨v,hv,(hd v).mpr ⟨hvt,?_⟩⟩
  obtain ⟨i,j,hui,hij,hvj,huv,hve⟩ := hv
  intro k d hk hvd
  have hv' : functionOn v j := ⟨_,hvj⟩
  rcases (hij k).mp (hv'.domain hvd) with hki|rfl
  · obtain ⟨b,_,hub,_⟩ := hui.2 k hki
    obtain rfl := hv'.single hvd (hub.mono huv)
    exact hua k d hk hub
  · obtain rfl := hv'.single hvd hve
    exact hea

namespace GroundGeneric
variable (hg : GroundGeneric P R G)
include hg

theorem ultra_eventually (h : groundUltraPresentation w Ω L U P R t) (hA : belongs A U) :
    ∃ n, belongs n w ∧ ∀ i e, ¬belongs i n → groundStemReads G Ω w L U i e → belongs e A := by
  obtain ⟨_,_,hu,_,_,hp,hr,_⟩ := h
  obtain ⟨D,hD⟩ := ground_separate P (exQ (belongsF 3 0 ⊓
    allQ (impQ (belongsF 4 2) (groundUltraAfterF 3 1 4)))) ![w,A]
  simp only [exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
    realize_groundUltraAfter] at hD
  have hd : groundDense P R D := by
    refine ⟨fun T h => ((hD T).mp h).1,?_⟩
    intro T ht
    obtain ⟨s,hT⟩ := (hp T).mp ht
    obtain ⟨S,hS,hST,h⟩ := hT.prune_large hu.1 hA
    have hsp := (hp S).mpr ⟨s,hS⟩
    exact ⟨S,(hD S).mpr ⟨hsp,h⟩,(hr.at_iff S T).mpr ⟨hsp,ht,hST⟩⟩
  obtain ⟨T,hTG,hTD⟩ := hg.meet D hd
  obtain ⟨_,n,hn,h⟩ := (hD T).mp hTD
  refine ⟨n,hn,?_⟩
  intro i e hi he
  obtain ⟨u,hu,hue⟩ := hg.ultra_reading_node hp hr he hTG
  exact h u hu i e hi hue

end GroundGeneric
end Michael.Internal
