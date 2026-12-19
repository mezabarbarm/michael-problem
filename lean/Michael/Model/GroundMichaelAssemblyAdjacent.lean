module

public import Michael.Model.GroundMichaelAssemblyLabel
public import Michael.Model.GroundSumTagGeneric
public import Michael.Forcing.GroundTailCoordinateTraces

/-! # Two-way traces on checked sets at an adjacent stage -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π D E m A w : M} {G H : Set M}

omit [M ⊨ ZFC.theory] in
theorem GroundTailTrace.pre_check {N D V : Type u} [language.Structure N]
    [N ⊨ ZFC.theory] [language.Structure D] [language.Structure V]
    {e : M → N} {a : N → D} {d : N → V} (tr : GroundTailTrace a d)
    (h : GroundTailCheck e w) : GroundTailTrace (a ∘ e) (d ∘ e) := by
  intro X Y
  obtain ⟨Z,hZ,he⟩ := tr (e X) Y
  exact ⟨Z,hZ,fun i hi => he _ ((h.mem _ _).mpr hi)⟩

variable [Countable M]

theorem groundTwoStep.coordinate_traces
    (h : groundTwoStep P R S L D E m π A)
    (ho : forcingOrder P R b) (hc : forcingOrder S L c)
    (hg : GroundGeneric P R G) (hH : GroundGeneric S L H)
    (hw : omegaSet w) (honto : ∀ p, belongs p P → ∃ x, graphAt π x p)
    (hG : {p | ∃ s ∈ H, graphAt π s p} = G) :
    let _ := hg.zfc ho
    let hr := h.order.interpreted ho hg
    ∀ {J : Set (hg.Extension ho.preorder)}
      (hj : GroundGeneric (hg.interpret ho.preorder ⟨D,h.order.1⟩)
        (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) J),
      (∀ v, v ∈ J ↔ ∃ s ∈ H, ∃ z : GroundName P, graphAt A s z.val ∧
        graphAt (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) (hg.interpret ho.preorder z) v) →
      GroundTailTrace (hj.embed hr ∘ hg.embed ho) (hH.embed hc) ∧
      GroundTailTrace (hH.embed hc) (hj.embed hr ∘ hg.embed ho) := by
  intro hM hr J hj hmem
  obtain ⟨B,Y,g⟩ := h.projection.factor h.preorder hg ho
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  have hf' : groundActiveGraph ho π A f := hf
  have hl := h.common_lift g (F := f) hf'
  have agree (s : M) (hs : s ∈ H) (p : M) (hp : graphAt π s p) : p ∈ G :=
    hG ▸ (show p ∈ {p | ∃ s ∈ H, graphAt π s p} from ⟨s,hs,hp⟩)
  let hJ := g.to_quotient hH agree
  let ht := g.forcing hc honto
  obtain ⟨toN,fromN⟩ := hl.image_traces hJ ht hj hr (by
    intro v
    rw [hmem]
    constructor
    · rintro ⟨s,hs,z,hz,hzv⟩
      obtain ⟨p,_,hsp,_⟩ := h.projection.graph.2 _ (hH.domain hs)
      exact ⟨_,⟨s,hs,rfl⟩,_,(hf'.at_label hg).mpr ⟨⟨p,agree s hs p hsp,hsp⟩,z,hz,rfl⟩,hzv⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,x,hx,hxv⟩
      obtain ⟨_,z,hz,rfl⟩ := (hf'.at_label hg).mp hx
      exact ⟨s,hs,z,hz,hxv⟩)
  exact ⟨(fromN.pre_check (hg.tail_check ho hw)).trans (g.trace hH hc hG hJ rfl ht),
    (g.trace_reverse hH hc hJ rfl ht).trans (toN.pre_check (hg.tail_check ho hw))⟩


section
variable {W K κ I C T Z t δ F H : M}

theorem GroundTagImage.adjacent
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hg : GroundGeneric H Z G) (ho : forcingOrder H Z t) (hδ : belongs δ κ)
    (hf : groundPrefixStage H Z T C w δ P R b F) :
    let hq := hg.project ho.preorder hf.proj
    let _ := hq.zfc hf.order
    ∀ {q z m : hq.Extension hf.order.preorder} {N : Set (hq.Extension hf.order.preorder)}
      (hN : GroundGeneric q z N) (hm : forcingOrder q z m),
      GroundTagImage T C K δ G hq hf.order q z m N →
      ∃ e A L l E, isSuccessor δ e ∧ belongs e κ ∧
        ∃ hk : groundPrefixStage H Z T C w e A L l E,
          let hsucc := hg.project ho.preorder hk.proj
          GroundTailTrace (hN.embed hm ∘ hq.embed hf.order) (hsucc.embed hk.order) ∧
          GroundTailTrace (hsucc.embed hk.order) (hN.embed hm ∘ hq.embed hf.order) := by
  intro hq hM q z m N hN hm himage
  obtain ⟨Q,V,k,Y,g,i,d,v,U,J,B,hg0,hY,hJ,hB,hU,hd,ht,hz,rfl,rfl,rfl,eq⟩ := himage
  obtain ⟨e,he⟩ := ground_successor δ
  have heκ := hs.second.limit hs.size hδ he
  obtain ⟨A,L,l,E,hk⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 heκ
  have hδe : isSubset δ e := fun _ h => (he _).mpr (.inl h)
  obtain ⟨π,hπ,_⟩ := ground_history_projection hk.histories hf.histories hδe
  have hproj := hπ.projection hs.omega hs.alphabet h.1 (hs.second.cardinal.1.1 e heκ) hδe
    (hs.second.cardinal.1.member hδ).1 hk.histories hf.histories hk.relation hf.relation
  obtain ⟨D,hd2,read⟩ := groundRegularReader.two_step_record hz hJ hB hU hd ht hs.omega
    (hs.second.cardinal.1.member hδ).1 he hs.alphabet.1 hY h.1.1 hg0 hf.histories
    hf.relation hk.histories hk.relation hf.order.preorder hk.order.preorder hπ hproj
  let hsucc := hg.project ho.preorder hk.proj
  have lift (l p : M) (hl : belongs l H) (hlp : graphAt F l p) :
      ∃ u, graphAt E l u ∧ graphAt π u p := by
    obtain ⟨u,hu,hlu,_⟩ := hk.proj.graph.2 _ hl
    exact ⟨u,hlu,(hπ.at_iff hk.histories hu p).mpr
      ((hf.restrict.2 _ _ hlp).nested (hk.restrict.2 _ _ hlu) ((h.2.2.1 _).mp hl).1.1 hδe)⟩
  have onto (p : M) (hp : belongs p P) : ∃ u, graphAt π u p := by
    obtain ⟨l,hl,hlp⟩ := hf.onto.2 p hp
    obtain ⟨u,_,hup⟩ := lift l p hl hlp
    exact ⟨u,hup⟩
  have agree : {p | ∃ u ∈ {u | ∃ l ∈ G, graphAt E l u}, graphAt π u p} =
      {p | ∃ l ∈ G, graphAt F l p} := by
    ext p
    constructor
    · rintro ⟨u,⟨l,hl,hlu⟩,hup⟩
      exact ⟨l,hl,(hf.restrict.at_iff h.2.2.1 (hg.domain hl) p).mpr
        ((hπ.2 _ _ hup).trans (hk.restrict.2 _ _ hlu))⟩
    · rintro ⟨l,hl,hlp⟩
      obtain ⟨u,hlu,hup⟩ := lift l p (hg.domain hl) hlp
      exact ⟨u,⟨l,hl,hlu⟩,hup⟩
  refine ⟨e,A,L,l,E,he,heκ,hk,hd2.coordinate_traces hf.order hk.order hq hsucc hs.omega onto
    agree hN ?_⟩
  intro y
  rw [eq]
  symm
  constructor
  · rintro ⟨u,⟨l,hl,hlu⟩,r,hur,hry⟩
    obtain ⟨x,hux,hdx⟩ := read u r.val hur
    exact ⟨l,hl,x,hux.mono (hk.restrict.2 _ _ hlu).2,r,hdx,hry⟩
  · rintro ⟨l,hl,x,hlx,r,hdx,hry⟩
    obtain ⟨u,hu,hlu,_⟩ := hk.proj.graph.2 _ (hg.domain hl)
    obtain ⟨r',hur,_⟩ := hd2.graph.entry hu
    obtain ⟨x',hux',hdx'⟩ := read u r' hur
    obtain rfl := ((h.2.2.1 l).mp (hg.domain hl)).1.1.single hlx (hux'.mono (hk.restrict.2 _ _ hlu).2)
    have heq := hdx'.eq hdx hf.order.preorder hJ hU hd hf.order.2.2.2.1
    have er := (hq.interpret_eq hf.order.preorder (⟨r',hdx'.name⟩ : GroundName P) r).mpr
      ⟨b,hq.top_mem hf.order,heq⟩
    exact ⟨u,⟨l,hl,hlu⟩,⟨r',hdx'.name⟩,hur,by rw [er]; exact hry⟩

end
end Michael.Internal
