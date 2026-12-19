module

public import Michael.Forcing.GroundLotteryComponentGeneric
public import Michael.Forcing.GroundTailFactorTrace

/-! # Transfer traces between a lottery and the selected component -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b Q Z c F : M} {G J : Set M}
variable (hg : GroundGeneric P R G) (hJ : GroundGeneric Q Z J)
variable (ho : forcingOrder P R b) (hq : forcingOrder Q Z c)

/-- A relation reading one filter cofinally through the other transfers
subsets of any old set. This does not presume an isomorphism of models. -/
theorem GroundGeneric.trace_of_filter_relation
    (hforward : ∀ p ∈ G, ∃ d ∈ G, graphAt R d p ∧ ∃ r ∈ J, graphAt F d r)
    (hback : ∀ d r, r ∈ J → graphAt F d r → d ∈ G) :
    GroundTailTrace (hg.embed ho) (hJ.embed hq) := by
  let _ := hJ.zfc hq
  intro X Y
  obtain ⟨V,rfl⟩ := hg.interpret_surjective ho.preorder Y
  let φ : Code 8 := exQ (graphAtF 0 8 6 ⊓ exQ
    (checkedNameF 1 3 7 9 ⊓ groundForceMemF 1 2 8 9 4))
  let v : Fin 6 → M := ![F,P,R,b,V.val,c]
  obtain ⟨T,hT⟩ := ground_graph Q X φ v
  have ht (z : M) : belongs z T ↔ ∃ r, belongs r Q ∧ ∃ x, belongs x X ∧
      (∃ d, graphAt F d r ∧ ∃ W, checkedName P b x W ∧ groundForceMem P R d W V.val) ∧
      pairCode z r x := by
    simp only [φ,v,hT,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_checkedName,realize_groundForceMem]
    rfl
  have htable (r x : M) (hr : belongs r Q) (hx : belongs x X) :
      graphAt T r x ↔ ∃ d, graphAt F d r ∧ groundForceMem P R d (ho.check x).val V.val := by
    constructor
    · rintro ⟨z,hz,hpair⟩
      obtain ⟨r',_,x',_,⟨d,hd,W,hW,hforce⟩,hpair'⟩ := (ht z).mp hz
      obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
      exact ⟨d,hd,hW.unique (ho.checked x) ▸ hforce⟩
    · rintro ⟨d,hd,hforce⟩
      obtain ⟨z,hz⟩ := pairCode_exists r x
      exact ⟨z,(ht z).mpr ⟨r,hr,x,hx,⟨d,hd,(ho.check x).val,ho.checked x,hforce⟩,hz⟩,hz⟩
  obtain ⟨J',hJ'⟩ := hJ.generic_value hq
  obtain ⟨B,hB⟩ := ground_separate (hJ.embed hq X)
    (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![J',hJ.embed hq T]
  have hb (u : hJ.Extension hq.preorder) : belongs u B ↔ belongs u (hJ.embed hq X) ∧
      ∃ v, belongs v J' ∧ graphAt (hJ.embed hq T) v u := by
    simp only [hB,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    rfl
  refine ⟨B,fun _ h => ((hb _).mp h).1,?_⟩
  intro x hx
  constructor
  · intro hy
    obtain ⟨p,hp,hf⟩ := (hg.interpret_mem ho.preorder (ho.check x) V).mp hy
    obtain ⟨d,_,hd,r,hr,hdr⟩ := hforward p hp
    exact (hb _).mpr ⟨(hJ.embed_mem hq x X).mpr hx,_,(hJ' _).mpr ⟨r,hr,rfl⟩,
      (hJ.embed_graph hq T r x).mpr ((htable r x (hJ.domain hr) hx).mpr
        ⟨d,hdr,hf.strengthen ho.preorder hd⟩)⟩
  · intro hy
    obtain ⟨_,u,hu,hux⟩ := (hb _).mp hy
    obtain ⟨r,hr,rfl⟩ := (hJ' u).mp hu
    obtain ⟨d,hdr,hfx⟩ := (htable r x (hJ.domain hr) hx).mp ((hJ.embed_graph hq T r x).mp hux)
    exact (hg.interpret_mem ho.preorder (ho.check x) V).mpr ⟨d,hback d r hr hdr,hfx⟩

variable {I i A p x : M}

theorem groundLottery.component_traces
    (h : groundLottery I F Q Z c) (hG : GroundGeneric Q Z J)
    (hA : graphAt F i A) (hi : belongs i I)
    (hinc : groundInclusionOrder A R)
    (hO : forcingOrder A R b)
    (hp : p ∈ J) (hpx : pairCode p i x) :
    ∃ K, ∃ hk : GroundGeneric A R K,
      (∀ x, x ∈ K ↔ ∃ p ∈ J, pairCode p i x) ∧
      GroundTailTrace (hG.embed h.order) (hk.embed hO) ∧
      GroundTailTrace (hk.embed hO) (hG.embed h.order) := by
  obtain ⟨K,hk,hmem,hJ'⟩ := h.generic_component hG hi hA hinc hp hpx
  obtain ⟨E,hE,hread⟩ := ground_definable_function A Q (pairCodeF 2 0 1) ![i]
    (fun y r => pairCode r i y) (fun _ _ => realize_pairCode _ _ _ _ _)
    (fun y _ => by
      obtain ⟨r,hr⟩ := pairCode_exists i y
      exact ⟨r,hr,fun _ hs => hs.unique hr⟩)
    (fun y hy r hr => h.pair_mem hi hA hy hr)
  have e (r y : M) (hy : belongs y A) : graphAt E y r ↔ pairCode r i y := hread y hy r
  obtain ⟨D,hD⟩ := ground_graph Q A (pairCodeF 1 0 2) ![i]
  have d (r y : M) (hr : belongs r Q) (hy : belongs y A) :
      graphAt D r y ↔ pairCode r i y := by
    constructor
    · rintro ⟨z,hz,hpair⟩
      obtain ⟨r',_,y',_,hm,hp'⟩ := (hD z).mp hz
      obtain ⟨rfl,rfl⟩ := hpair.inj hp'
      exact (realize_pairCode _ _ _ _ _).mp hm
    · intro hc
      obtain ⟨z,hz⟩ := pairCode_exists r y
      exact ⟨z,(hD z).mpr ⟨r,hr,y,hy,(realize_pairCode _ _ _ _ _).mpr hc,hz⟩,hz⟩
  refine ⟨K,hk,hmem,hG.trace_of_filter_relation hk h.order hO (F := D) ?_ ?_,
    hk.trace_of_filter_relation hG hO h.order (F := E) ?_ ?_⟩
  · intro q hq'
    rcases (hJ' q).mp hq' with rfl | ⟨y,hy,hqy⟩
    · have hx := (hmem x).mpr ⟨p,hp,hpx⟩
      exact ⟨p,hp,h.order.2.2.2.2 _ (hG.domain hp),x,hx,
        (d _ _ (hG.domain hp) (hk.domain hx)).mpr hpx⟩
    · exact ⟨q,hq',h.order.preorder.1 _ (hG.domain hq'),y,hy,
        (d _ _ (hG.domain hq') (hk.domain hy)).mpr hqy⟩
  · intro r y hy hr
    have hrr := hr
    obtain ⟨z,hz,hpair⟩ := hr
    obtain ⟨r',hr',y',_,_,hpair'⟩ := (hD z).mp hz
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact (hJ' r).mpr (.inr ⟨y,hy,(d _ _ hr' (hk.domain hy)).mp hrr⟩)
  · intro y hy
    obtain ⟨r,hr,hry⟩ := (hmem y).mp hy
    exact ⟨y,hy,hO.preorder.1 _ (hk.domain hy),r,hr,(e _ _ (hk.domain hy)).mpr hry⟩
  · intro y r hr hEr
    have hy := (show functionOn E A from ⟨Q,hE⟩).domain hEr
    exact (hmem y).mpr ⟨r,hr,(e r y hy).mp hEr⟩

end Michael.Internal
