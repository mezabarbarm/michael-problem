module

public import Michael.Ultra.GroundUltraGenericSelected
public import Michael.Ultra.GroundUltraGenericStemEdges

/-! # From pure readings on the generic tree to uniformity of the row tests

One function a is fixed in the ground before q. A q-dependent pruning
then yields a single threshold for all the narrow sets at once.
The finite branch need only be pulled back up to the current edge.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {z E H V W : hg.Extension ho.preorder} {C F : M}

set_option maxHeartbeats 1500000 in
theorem ultraBranch.uniform (hz : hg.ultraBranch ho w Ω L U z)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hsel : groundUltraSelectors Ω w U)
    (hc : groundUltraChain (hg.embed ho w) z E H)
    (htab : groundNodeTables w t C F)
    (hV : hg.ultraEvaluation ho w C z V) (hW : hg.ultraEvaluation ho w F z W)
    (hread : hg.ultraSelection ho w Ω z E) :
    groundSlowUniform (hg.embed ho w) E W H V (hg.ultraOld ho w) := by
  let _ := hg.zfc ho
  intro D hD hsub hwidth
  obtain ⟨T,S,hTG,hS,hSel,hr⟩ := hread D hD hsub hwidth
  obtain ⟨_,hT⟩ := (h.2.2.2.2.2.1 T).mp (hg.domain hTG)
  have hTt := hT.le_full h.2.2.2.2.2.2.2
  obtain ⟨Z,hZ,_⟩ := ground_sequences Ω hw
  have hcount : embeds T w := embeds.of_subset (hT.subset_sequences hZ)
    (hZ.countable hw (h.1.countable hw))
  obtain ⟨a,ha,hsucc⟩ := hsel.slow_successors h.2.2.1.1 h.1 hw hcount hS hSel hTt
    htab.prev htab.left
  refine ⟨_,⟨a,ha.1,rfl⟩,⟨hg.embed_function ho ha.1,hg.embed_slow_mono ho ha.2.1,?_⟩,?_⟩
  · intro j b hjb
    obtain ⟨j,b,hjb0,rfl,rfl⟩ := (hg.graph_embed_iff ho a j b).mp hjb
    exact (hg.embed_subset ho j b).mpr (ha.2.2 j b hjb0)
  rintro _ ⟨q,hq,rfl⟩ hq'
  have hqp : groundBairePlus w q := ⟨hq,fun j b hjb =>
    (hg.embed_subset ho j b).mp (hq'.2 _ _ ((hg.embed_graph ho q j b).mpr hjb))⟩
  obtain ⟨J,hJ,hchoice⟩ := hsucc q hqp
  obtain ⟨n,hn,hafter⟩ := hg.ultra_eventually_stem_edges hw h hTG hJ
  refine ⟨_,(hg.embed_mem ho n w).mpr hn,?_⟩
  intro x hx hxn l m r Y v hxl hxm hxr hxY hv
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho x w).mp hx
  obtain ⟨b,hb,_⟩ := hc.entries.entry hx
  obtain ⟨i',e,hie,eq,rfl⟩ := (hz.reads _ b).mp hb
  obtain rfl := hg.embed_injective ho eq
  obtain ⟨K,hKG,u,s,A,hU,_,hs,hsT,hsA,heA⟩ := hafter i e
    (fun e => hxn ((hg.embed_mem ho i n).mpr e)) hie
  have hseg := hz.stem_restrict hKG hU hs
  obtain ⟨B,hsB,_⟩ := hS.entry hsT
  obtain ⟨c,_,hsc,_⟩ := htab.prev.2 s (hTt s hsT)
  obtain ⟨d,_,hsd,_⟩ := htab.left.2 s (hTt s hsT)
  obtain rfl := hV.fn.single hx hxr (hV.at_node hc.entries htab.prev hi hseg hsc)
  obtain rfl := hW.fn.single hx hxl (hW.at_node hc.entries htab.left hi hseg hsd)
  obtain ⟨X,hX,_⟩ := hc.rows.entry hx
  have hp := (hc.pairing _ _ _ _ hb hX hxm).1
  have he := hz.fn.value hx hb
  obtain ⟨k,Z,hp0,_⟩ := (h.1 e).mp ((hg.embed_mem ho e Ω).mp he)
  obtain ⟨rfl,rfl⟩ := hp.inj ((hg.embed_pair ho e k Z).mpr hp0)
  obtain ⟨v,hv0,rfl⟩ := (hg.belongs_embed_iff ho v Z).mp (hsub _ _ _ hxY hX v hv)
  have hev := hr i e s B hi hb hseg hsB Y v hxY hv
  exact hg.embed_slow_test ho ((hchoice s A hsA).2 B c d hsB hsc hsd e k Z v heA hp0 hv0 hev)

end GroundGeneric
end Michael.Internal
