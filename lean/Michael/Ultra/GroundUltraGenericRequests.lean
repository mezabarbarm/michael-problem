module

public import Michael.Ultra.GroundUltraGenericPruning

/-! # Actual generic rows and the eventual domination requests for all old functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

/-- Each entry is a nonempty finite row of nondecreasing words of
one positive length, and the sequence of lengths strictly increases. -/
structure groundUltraChain (w z E H : M) : Prop where
  entries : functionOn z w
  rows : functionOn E w
  lengths : functionGraph H w w
  pairing : ∀ i e A m, graphAt z i e → graphAt E i A → graphAt H i m →
    pairCode e m A ∧ groundUltraRow w m A
  increasing : ∀ i j m n, belongs i j → graphAt H i m → graphAt H j n → belongs m n

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

def ultraOld (w : M) (x : hg.Extension ho.preorder) : Prop :=
  ∃ g, functionGraph g w w ∧ x = hg.embed ho g

variable {hg ho}
variable {z E H : hg.Extension ho.preorder}

theorem ultraBranch.increasing (hz : hg.ultraBranch ho w Ω L U z)
    (h : groundUltraPresentation w Ω L U P R t)
    {i j m n : hg.Extension ho.preorder} (hij : belongs i j)
    (hi : groundUltraDigit z (hg.embed ho L) i m)
    (hj : groundUltraDigit z (hg.embed ho L) j n) : belongs m n := by
  obtain ⟨_,_,_,_,_,hp,hr,_⟩ := h
  obtain ⟨x,hix,hxm⟩ := hi
  obtain ⟨y,hjy,hyn⟩ := hj
  obtain ⟨i,e,⟨T,ht,s,hT,hse⟩,rfl,rfl⟩ := (hz.reads i x).mp hix
  obtain ⟨j,d,hjd,rfl,rfl⟩ := (hz.reads j y).mp hjy
  obtain ⟨e',a,hea,eq,rfl⟩ := (hg.graph_embed_iff ho L _ m).mp hxm
  obtain ⟨d',b,hdb,eq',rfl⟩ := (hg.graph_embed_iff ho L _ n).mp hyn
  obtain rfl := hg.embed_injective ho eq
  obtain rfl := hg.embed_injective ho eq'
  obtain ⟨u,hu,hud⟩ := hg.ultra_reading_node hp hr hjd ht
  exact (hg.embed_mem ho a b).mpr ((hT.2 u hu).2.1.2 i j a b
    ((hg.embed_mem ho i j).mp hij) ⟨e,hse.mono (hT.2 u hu).1,hea⟩ ⟨d,hud,hdb⟩)

theorem ultraBranch.pairing (hz : hg.ultraBranch ho w Ω L U z)
    (h : groundUltraPresentation w Ω L U P R t)
    {i e : hg.Extension ho.preorder} (hie : graphAt z i e) :
    ∃ m A, graphAt (hg.embed ho L) e m ∧ pairCode e m A ∧
      groundUltraRow (hg.embed ho w) m A := by
  let _ := hg.zfc ho
  have he := hz.fn.value ((show functionOn z _ from ⟨_,hz.fn⟩).domain hie) hie
  obtain ⟨e,he0,rfl⟩ := (hg.belongs_embed_iff ho e Ω).mp he
  obtain ⟨m,A,hp,hm,hne,hfin,hne',hall⟩ := (h.1 e).mp he0
  refine ⟨_,_,(hg.embed_graph ho L e m).mpr ((h.2.1.2 e he0 m).mpr ⟨A,hp⟩),
    (hg.embed_pair ho e m A).mpr hp,(hg.embed_mem ho m w).mpr hm,
    fun e => hne (fun x hx => e _ ((hg.embed_mem ho x m).mpr hx)),hg.embed_finite ho hfin,
    fun e => hne' (fun x hx => e _ ((hg.embed_mem ho x A).mpr hx)),?_⟩
  intro v hv
  obtain ⟨v,hv0,rfl⟩ := (hg.belongs_embed_iff ho v A).mp hv
  exact ⟨hg.embed_function ho (hall v hv0).1,hg.embed_slow_mono ho (hall v hv0).2⟩

set_option maxHeartbeats 700000 in
theorem ultraBranch.chain (hz : hg.ultraBranch ho w Ω L U z)
    (h : groundUltraPresentation w Ω L U P R t) :
    ∃ E H, groundUltraChain (hg.embed ho w) z E H := by
  let _ := hg.zfc ho
  have hzon : functionOn z (hg.embed ho w) := ⟨_,hz.fn⟩
  obtain ⟨H,hH,hL⟩ := ground_uniformize (hg.embed ho w)
    (groundUltraDigitF 0 1 2 3) ![z,hg.embed ho L] (by
      intro i hi
      obtain ⟨e,hie,_⟩ := hzon.entry hi
      obtain ⟨m,_,hem,_⟩ := hz.pairing h hie
      exact ⟨m,(realize_groundUltraDigit _ _ _ _ _ _).mpr ⟨e,hie,hem⟩⟩)
  simp only [realize_groundUltraDigit] at hL
  obtain ⟨E,hE,hp⟩ := ground_uniformize (hg.embed ho w)
    (exQ (exQ (graphAtF 0 1 3 ⊓ pairCodeF 3 4 2))) ![z] (by
      intro i hi
      obtain ⟨e,hie,_⟩ := hzon.entry hi
      obtain ⟨m,A,_,hp,_⟩ := hz.pairing h hie
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_pairCode]
      exact ⟨A,e,m,hie,hp⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_pairCode] at hp
  have hon : functionOn (hg.embed ho L) (hg.embed ho Ω) := ⟨_,hg.embed_function ho h.2.1.1⟩
  refine ⟨E,H,hzon,hE,hH.bounded_by ?_,?_,fun _ _ _ _ hij him hjn =>
    hz.increasing h hij (hL _ _ him) (hL _ _ hjn)⟩
  · intro i m him
    obtain ⟨e,_,hem⟩ := hL i m him
    exact (hg.embed_function ho h.2.1.1).value (hon.domain hem) hem
  · intro i e A m hie hiA him
    obtain ⟨d,hid,hdm⟩ := hL i m him
    obtain rfl := hzon.single hie hid
    obtain ⟨a,B,hea,hp',hb⟩ := hz.pairing h hie
    obtain rfl := hon.single hdm hea
    obtain ⟨c,b,hic,hpc⟩ := hp i A hiA
    obtain rfl := hzon.single hie hic
    obtain rfl := (hp'.inj hpc).2
    exact ⟨hp',hb⟩

theorem ultraBranch.requests (hz : hg.ultraBranch ho w Ω L U z)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hc : groundUltraChain (hg.embed ho w) z E H) :
    groundSlowRequests (hg.embed ho w) E (hg.ultraOld ho w) := by
  let _ := hg.zfc ho
  rintro _ ⟨g,hg',rfl⟩
  obtain ⟨k,hk,_⟩ := hw.1.1
  obtain ⟨B,hB,hb⟩ := h.2.2.2.2.1 k hk g hg'
  obtain ⟨n,hn,h⟩ := hg.ultra_eventually h hB
  refine ⟨_,(hg.embed_mem ho n w).mpr hn,?_⟩
  intro i A hiA hin
  have hi := hc.rows.domain hiA
  obtain ⟨m,_,him,_⟩ := hc.lengths.2 i hi
  obtain ⟨e,hie,_⟩ := hc.entries.entry hi
  have hp := (hc.pairing i e A m hie hiA him).1
  obtain ⟨i,e,hread,rfl,rfl⟩ := (hz.reads i e).mp hie
  obtain ⟨l,D,hp',_,v,hv,hv'⟩ := ((hb e).mp (h i e
    (fun h => hin ((hg.embed_mem ho i n).mpr h)) hread)).2
  obtain rfl := (hp.inj ((hg.embed_pair ho e l D).mpr hp')).2
  refine ⟨_,(hg.embed_mem ho v D).mpr hv,?_⟩
  intro j a b hja hjb
  obtain ⟨j,a,hja',rfl,rfl⟩ := (hg.graph_embed_iff ho g j a).mp hja
  obtain ⟨j',b,hjb',eq,rfl⟩ := (hg.graph_embed_iff ho v _ b).mp hjb
  obtain rfl := hg.embed_injective ho eq
  exact (hg.embed_subset ho a b).mpr (hv' j a b hja' hjb')

end GroundGeneric
end Michael.Internal
