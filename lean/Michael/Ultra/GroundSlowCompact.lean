module

public import Michael.Ultra.GroundSlowCode
public import Michael.Forcing.GroundCluster

/-! # Prefix continuity and existence of the compact family

One selects approximate input words in the model, takes an internal
cluster point, and uses that output below n depends only on input
below n. No identification of the ambient and internal naturals is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w B E L U C F G y z n v v' K X : M}

theorem groundSlowPeak.agree (hw : omegaSet w) (hn : belongs n w)
    (hv : functionGraph v w w) (hv' : functionGraph v' w w)
    (hy : functionGraph y w w) (hz : functionGraph z w w)
    (hp : groundSlowPeak v y) (hp' : groundSlowPeak v' z)
    (h : samePrefix v v' n) : samePrefix y z n := by
  intro k hk b
  have hkw := hw.transitive n hn k hk
  obtain ⟨a,_,ha,_⟩ := hy.2 k hkw
  obtain ⟨c,_,hc,_⟩ := hz.2 k hkw
  obtain ⟨i,hik,hia⟩ := (hp k a ha).2
  obtain ⟨j,hjk,hjc⟩ := (hp' k c hc).2
  have hi := (show functionOn v w from ⟨w,hv⟩).domain hia
  have hj := (show functionOn v' w from ⟨w,hv'⟩).domain hjc
  have hin := (hw.member_ordinal hi).subset_mem (hw.member_ordinal hkw) (hw.member_ordinal hn) hik hk
  have hjn := (hw.member_ordinal hj).subset_mem (hw.member_ordinal hkw) (hw.member_ordinal hn) hjk hk
  have hac := (hp' k c hc).1 i a hik ((h i hin a).mp hia)
  have hca := (hp k a ha).1 j c hjk ((h j hjn c).mpr hjc)
  have e : a = c := extensionality (fun x => ⟨hac x,hca x⟩)
  subst c
  exact ⟨fun h => (hy.single hkw ha h) ▸ hc,fun h => (hz.single hkw hc h) ▸ ha⟩

namespace groundSlowLayout
variable (h : groundSlowLayout w B E L U C)
include h

theorem agree (hw : omegaSet w) (hn : belongs n w)
    (hp : groundSlowValue w B E L U C F y) (hp' : groundSlowValue w B E L U C G z)
    (hFG : samePrefix F G n) : samePrefix y z n := by
  obtain ⟨v,hF,hv,hy,hp,hb⟩ := hp
  obtain ⟨v',_,hv',hz,hp',hb'⟩ := hp'
  apply hp.agree hw hn hv hv' hy hz hp'
  intro k hk b
  have hkw := hw.transitive n hn k hk
  obtain ⟨i,l,m,hil,him,hlk,hkm⟩ := h.cover hw hkw
  have hi := h.left.domain hil
  obtain ⟨l',m',r,A,hil',him',hir,hiA,_,hil₀,hrow⟩ := h.row i hi
  obtain rfl := h.left.single hil hil'
  obtain rfl := h.right.single him him'
  have hin := (hw.member_ordinal hi).subset_mem (hw.member_ordinal hkw) (hw.member_ordinal hn)
    (fun x hx => hlk x (hil₀ x hx)) hk
  obtain ⟨t,_,hit,_⟩ := hF.1.2 i hi
  have hit' := (hFG i hin t).mp hit
  have ht := (hrow.2.2.2.2 t (hF.2 i t A hit hiA)).1
  obtain ⟨a,_,ha,_⟩ := hv.2 k hkw
  obtain ⟨c,_,hc,_⟩ := hv'.2 k hkw
  have e := ht.single hkm ((hb i l m r t hil him hir hit).2 k a hlk hkm ha)
    ((hb' i l m r t hil him hir hit').2 k c hlk hkm hc)
  subst c
  exact ⟨fun h => (hv.single hkw ha h) ▸ hc,fun h => (hv'.single hkw hc h) ▸ ha⟩

set_option maxHeartbeats 500000 in
theorem closed (hw : omegaSet w) (hX : baireSpace X w)
    (hK : ∀ y, belongs y K ↔ groundSlowImage w B E L U C y) :
    groundPrefixClosed K X w := by
  intro f hf happ
  let φ : Code 9 := exQ (groundSlowValueF 0 1 2 3 4 5 8 9 ⊓ samePrefixF 6 9 7)
  have he (k F : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,B,E,L,U,C,f] k) F) ↔
      ∃ g, groundSlowValue w B E L U C F g ∧ samePrefix f g k := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundSlowValue,realize_samePrefix]
    rfl
  obtain ⟨Y,hY,happrox⟩ := ground_uniformize w φ ![w,B,E,L,U,C,f] (by
    intro k hk
    obtain ⟨g,hg,hfg⟩ := happ k hk
    obtain ⟨F,hF⟩ := (hK g).mp hg
    exact ⟨F,(he k F).mpr ⟨g,hF,hfg⟩⟩)
  simp only [he] at happrox
  have hword (k F : M) (hF : graphAt Y k F) : groundLabelWord w B E F := by
    obtain ⟨g,⟨_,hF,_⟩,_⟩ := happrox k F hF
    exact hF
  obtain ⟨F,hF,hcl⟩ := ground_cluster hw hY (fun k F h => (hword k F h).1) (by
    intro i hi
    obtain ⟨A,hA,_⟩ := h.alphabet.1.entry hi
    refine ⟨A,(h.alphabet.2 i A hA).2.1,?_⟩
    rintro k t ⟨G,hG,hGt⟩
    exact (hword k G hG).2 i t A hGt hA)
  have hwF : groundLabelWord w B E F := by
    refine ⟨hF,?_⟩
    intro i t A hit hiA
    obtain ⟨n,hn,hs⟩ := hw.1.2 i (h.alphabet.1.domain hiA)
    obtain ⟨k,G,hG,_,hp⟩ := hcl n hn
    exact (hword k G hG).2 i t A ((hp i ((hs i).mpr (.inr rfl)) t).mp hit) hiA
  obtain ⟨v,g,hv,hg,hpeak,hb⟩ := h.output hw hwF
  have hg' : groundSlowValue w B E L U C F g := ⟨v,hwF,hv,hg,hpeak,hb⟩
  suffices f = g by subst f; exact (hK g).mpr ⟨F,hg'⟩
  apply samePrefix.ext hw ((hX f).mp hf) hg
  intro n hn
  obtain ⟨k,G,hG,hnk,hFG⟩ := hcl n hn
  obtain ⟨z,hz,hfz⟩ := happrox k G hG
  exact (hfz.restrict ((hw.member_ordinal (hY.domain hG)).1 n hnk)).trans
    (h.agree hw hn hg' hz hFG).symm

theorem digits (hw : omegaSet w) (hC : functionGraph C w w)
    (hK : ∀ y, belongs y K ↔ groundSlowImage w B E L U C y) :
    groundCoordinateFinite K w := by
  intro k hk
  obtain ⟨i,l,m,hil,him,_,hkm⟩ := h.cover hw hk
  have hi := h.left.domain hil
  obtain ⟨_,m',r,A,_,him',hir,hiA,_,_,hrow⟩ := h.row i hi
  obtain rfl := h.right.single him him'
  have hr := hC.value hi hir
  obtain ⟨D,hD,he⟩ := ground_definable_function A w (graphAtF 1 0 2) ![k]
    (fun t b => graphAt t k b) (fun _ _ => realize_graphAt _ _ _ _ _)
    (fun t ht => (show functionOn t m from ⟨w,(hrow.2.2.2.2 t ht).1⟩).entry hkm)
    (fun t ht _ hb => (hrow.2.2.2.2 t ht).1.value hkm hb)
  obtain ⟨d,hd,hbound⟩ := hrow.2.2.1.values_bounded hw hD
  obtain ⟨e,he',hde,hre⟩ := hw.bound_step hd hr
  refine ⟨e,groundFinite.omega_member he',?_⟩
  intro y hy b hyb
  obtain ⟨F,v,hF,hv,_,hp,hs⟩ := (hK y).mp hy
  obtain ⟨t,_,hit,_⟩ := hF.1.2 i hi
  have ht := hF.2 i t A hit hiA
  obtain ⟨htf,htm⟩ := hrow.2.2.2.2 t ht
  have hb := hs i l m r t hil him hir hit
  obtain ⟨j,hjk,hjb⟩ := (hp k b hyb).2
  have hj := (show functionOn v w from ⟨w,hv⟩).domain hjb
  have hbw := hv.value hj hjb
  by_cases hjl : belongs j l
  · exact (hw.member_ordinal hbw).subset_mem (hw.member_ordinal hr) (hw.member_ordinal he')
      (hb.1 j b hjl hjb) hre
  have hlj : isSubset l j := by
    obtain ⟨l',_,_,_,hil',_,_,_,hl,_,_⟩ := h.row i hi
    obtain rfl := h.left.single hil hil'
    rcases ground_ordinal_compare (hw.member_ordinal hl) (hw.member_ordinal hj) with e|rfl|e
    · exact (hw.member_ordinal hj).1 l e
    · exact fun _ h => h
    · exact (hjl e).elim
  have hjm := (hw.member_ordinal hj).subset_mem (hw.member_ordinal hk)
    (hw.member_ordinal hrow.1) hjk hkm
  have hjt := hb.2 j b hlj hjm hjb
  obtain ⟨c,hc,hkc,_⟩ := htf.2 k hkm
  have hcd := hbound t c ht ((he t ht c).mpr hkc)
  rcases ((hw.member_ordinal hj).subset_iff_le (hw.member_ordinal hk)).mp hjk with e'|rfl
  · exact hde b ((hw.member_ordinal hbw).subset_mem (hw.member_ordinal hc)
      (hw.member_ordinal hd) (htm j k b c e' hjt hkc) hcd)
  · exact hde b ((htf.single hkm hkc hjt) ▸ hcd)

theorem compact (hw : omegaSet w) (hC : functionGraph C w w) (hX : baireSpace X w) :
    ∃ K, isSubset K X ∧ baireCompact K X w ∧
      ∀ y, belongs y K ↔ groundSlowImage w B E L U C y := by
  obtain ⟨K,hK⟩ := groundSlowImage.set hX B E L U C
  have hsub : isSubset K X := by
    intro y hy
    obtain ⟨_,_,_,_,hf,_⟩ := (hK y).mp hy
    exact (hX y).mpr hf
  exact ⟨K,hsub,(h.closed hw hX hK).compact hw hX hsub (h.digits hw hC hK),hK⟩

end groundSlowLayout
end Michael.Internal
