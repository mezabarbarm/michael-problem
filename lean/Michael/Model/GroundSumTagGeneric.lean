module

public import Michael.Model.GroundTagLift
public import Michael.Model.GroundTagSuccessor

/-! # Reading a selected tag in the generic of the given iteration

Keep the actual reader of the table at the chosen index. The coordinate
filter is characterized by an iff with the decoded letters of the full
filter, not merely by its existence over the prefix. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {P R b w W K κ I C T H Z t δ F j s : M}
  {G G' : Set M} {hg : GroundGeneric H Z G} {ho : forcingOrder H Z t}

def GroundTagImage (T C K δ : M) (G : Set M) (hq : GroundGeneric P R G')
    (hb : forcingOrder P R b) (q z m : hq.Extension hb.preorder)
    (N : Set (hq.Extension hb.preorder)) : Prop :=
  ∃ Q V k Y g i d v U J B, graphAt T δ g ∧ graphAt C δ Y ∧
    groundChildren J Q ∧ groundRegularCarrier P R B ∧ groundRegularMembers P R Q J B U ∧
    groundRegularReader U K i v Y d ∧ groundRegularTable P R Q V d Y g ∧
    ∃ hz : groundRegularOrder P R Q V k, q = hq.interpret hb.preorder ⟨Q,hz.1⟩ ∧
      z = hq.interpret hb.preorder ⟨V,hz.2.1⟩ ∧ m = hq.interpret hb.preorder ⟨k,hz.2.2.1⟩ ∧
      ∀ a, a ∈ N ↔ ∃ l ∈ G, ∃ x, graphAt l δ x ∧ ∃ r : GroundName P,
        groundRegularDecodes P R Q d x r.val ∧ graphAt z (hq.interpret hb.preorder r) a

theorem groundTagRecord.read (hr : groundTagRecord T C w K j δ s)
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper H Z w)
    (hg : GroundGeneric H Z G) (ho : forcingOrder H Z t) (hδ : belongs δ κ) (hsG : s ∈ G) :
    ∃ P R b F, ∃ hf : groundPrefixStage H Z T C w δ P R b F,
      let hq := hg.project ho.preorder hf.proj
      ∃ q z m, ∃ (N : Set (hq.Extension hf.order.preorder)), groundSum (hq.embed hf.order w) q z m ∧
        GroundGeneric q z N ∧ (∃ y ∈ N, ∃ x, pairCode y (hq.embed hf.order j) x) ∧
        GroundTagImage T C K δ G hq hf.order q z m N := by
  obtain ⟨P,R,b,Q,V,m,Y,i,g,S,x,hP,hR,hb,hord,hY,hg0,hS,hstep,hsx,hz,J,B,U,v,d,z,a,
    hJ,hi,hB,hU,hv,hrv,hd,ht,hdecode,hcheck,hforce⟩ := hr
  obtain ⟨P',R',b',F,hf'⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hδ
  have ep : P' = P := extensionality fun x => (hf'.histories x).trans (hP x).symm
  subst P'
  have er : R' = R := extensionality fun x => (hf'.relation x).trans (hR x).symm
  subst R'
  have eb : b' = b := (ground_blank δ).unique hf'.blank hb
  subst b'
  obtain ⟨e,he⟩ := ground_successor δ
  have heκ := hs.second.limit hs.size hδ he
  obtain ⟨A,L,l,E,hk⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 heκ
  have hδe : isSubset δ e := fun _ h => (he _).mpr (.inl h)
  obtain ⟨π,hπ,_⟩ := ground_history_projection hk.histories hf'.histories hδe
  have hproj := hπ.projection hs.omega hs.alphabet h.1 (hs.second.cardinal.1.1 e heκ) hδe
    (hs.second.cardinal.1.member hδ).1 hk.histories hf'.histories hk.relation hf'.relation
  obtain ⟨D,hd2,read⟩ := groundRegularReader.two_step_record hz hJ hB hU hd ht hs.omega
    (hs.second.cardinal.1.member hδ).1 he hs.alphabet.1 hY h.1.1 hg0 hf'.histories
    hf'.relation hk.histories hk.relation hf'.order.preorder hk.order.preorder hπ hproj
  let hq := hg.project ho.preorder hf'.proj
  let hsucc := hg.project ho.preorder hk.proj
  obtain ⟨N,hN,hmem⟩ := hd2.generic_coordinate hf'.order hq hsucc (by
    rintro u ⟨l,hl,hlu⟩ p hup
    exact ⟨l,hl,(hf'.restrict.at_iff h.2.2.1 (hg.domain hl) p).mpr
      ((hπ.2 _ _ hup).trans (hk.restrict.2 _ _ hlu))⟩)
  let Q' := hq.interpret hf'.order.preorder ⟨Q,hz.1⟩
  let V' := hq.interpret hf'.order.preorder ⟨V,hz.2.1⟩
  have eq (y : hq.Extension hf'.order.preorder) :
      y ∈ N ↔ ∃ l ∈ G, ∃ x, graphAt l δ x ∧ ∃ r : GroundName P,
        groundRegularDecodes P R Q d x r.val ∧ graphAt V' (hq.interpret hf'.order.preorder r) y := by
    rw [hmem]
    constructor
    · rintro ⟨u,⟨l,hl,hlu⟩,r,hur,hry⟩
      obtain ⟨x,hux,hdx⟩ := read u r.val hur
      exact ⟨l,hl,x,hux.mono (hk.restrict.2 _ _ hlu).2,r,hdx,hry⟩
    · rintro ⟨l,hl,x,hlx,r,hdx,hry⟩
      obtain ⟨u,hu,hlu,_⟩ := hk.proj.graph.2 _ (hg.domain hl)
      obtain ⟨r',hur,_⟩ := hd2.graph.entry hu
      obtain ⟨x',hux',hdx'⟩ := read u r' hur
      obtain rfl := ((h.2.2.1 l).mp (hg.domain hl)).1.1.single hlx (hux'.mono (hk.restrict.2 _ _ hlu).2)
      have heq := hdx'.eq hdx hf'.order.preorder hJ hU hd hf'.order.2.2.2.1
      have er := (hq.interpret_eq hf'.order.preorder (⟨r',hdx'.name⟩ : GroundName P) r).mpr
        ⟨b,hq.top_mem hf'.order,heq⟩
      exact ⟨u,⟨l,hl,hlu⟩,⟨r',hdx'.name⟩,hur,by rw [er]; exact hry⟩
  refine ⟨P,R,b,F,hf',_,_,_,N,h.actual_step hs hp hδ hf' hq hz hstep,hN,?_,
    Q,V,m,Y,g,i,d,v,U,J,B,hg0,hY,hJ,hB,hU,hd,ht,hz,rfl,rfl,rfl,eq⟩
  rw [hcheck.unique (hf'.order.checked j)] at hforce
  let r : GroundName P := ⟨z,hdecode.name⟩
  let vv : Fin 3 → GroundName P := ![⟨Q,hz.1⟩,hf'.order.check j,r]
  have ev : Subtype.val ∘ vv = ![Q,(hf'.order.check j).val,z] := by funext i; fin_cases i <;> rfl
  have hh := (hq.truth hf'.order.preorder groundTagPairF vv).mpr
    ⟨b,hq.top_mem hf'.order,by rw [ev]; exact hforce⟩
  rw [realize_groundTagPair] at hh
  exact ⟨hq.interpret hf'.order.preorder r,(eq _).mpr ⟨s,hsG,x,hsx,r,hdecode,
    (hz.interpreted hf'.order hq).1 _ hh.1⟩,hh.2⟩

end Michael.Internal
