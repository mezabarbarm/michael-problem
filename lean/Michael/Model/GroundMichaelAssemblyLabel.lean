module

public import Michael.Model.GroundMichaelAssemblyCompact
public import Michael.Forcing.GroundLotteryComponentTrace
public import Michael.Model.GroundSum

/-! # The first compact conclusion for a genuine label component
The two stages are given by projections from the actual final order.
All transfer takes place on checked old sets, not via postulated
elementary embeddings between extensions.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t Q Z q π A L b F w : M} {G H : Set M}

def GroundGeneric.insertionAt (hq : GroundGeneric Q Z H) (hs : forcingOrder Q Z q)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R t) (w : M)
    (d : hq.Extension hs.preorder) (B : hg.Extension ho.preorder) : Prop :=
  let tr := GroundRealTrace hq hs hg ho w
  ∃ E, isSubset E B ∧ baireCompact E B (hg.embed ho w) ∧
    (∀ y, belongs y E → ∃ f, (∃ z, tr z f) ∧ groundEventuallyLE y f (hg.embed ho w)) ∧
    ∀ Y, groundInsertionFamily (hq.embed hs w) d Y →
      ∃ z, belongs z Y ∧ ∃ x, tr z x ∧ ∃ y, belongs y E ∧ groundEventuallyLE x y (hg.embed ho w)

theorem GroundProjection.insertion_at_label
    (pr : GroundProjection π P R Q Z) (st : GroundProjection F P R A L)
    (ho : forcingOrder P R t) (hs : forcingOrder Q Z q) (hb : forcingOrder A L b)
    (hg : GroundGeneric P R G) (hw : omegaSet w)
    (hl : (hg.project ho.preorder st).hasFactorLaver hb F P R w) :
    let hq := hg.project ho.preorder pr
    let _ := hq.zfc hs
    ∀ {d l r α D J : hq.Extension hs.preorder}
      {U : Set (hq.Extension hs.preorder)}
      (hD : groundLabelOrder (hq.embed hs w) l r α D J)
      (hJ : GroundGeneric D J U),
      functionGraph d (hq.embed hs w) (hq.embed hs w) →
      GroundTailTrace (hJ.embed hD.order ∘ hq.embed hs) ((hg.project ho.preorder st).embed hb) →
      GroundTailTrace ((hg.project ho.preorder st).embed hb) (hJ.embed hD.order ∘ hq.embed hs) →
      ∀ {B : hg.Extension ho.preorder}, baireSpace B (hg.embed ho w) →
        hq.insertionAt hs hg ho w d B := by
  intro hq hM d l r α D J U hD hJ hd tr back B hB
  let _ : Countable (hq.Extension hs.preorder) := (hq.interpret_surjective hs.preorder).countable
  let _ := hg.zfc ho
  let _ := hJ.zfc hD.order
  have hw' := hq.embed_omega hs hw
  let c := (hq.tail_check hs hw).comp (hJ.tail_check hD.order hw')
  let k := hg.tail_check ho hw
  obtain ⟨C,hC,_⟩ := ground_functions (hJ.embed hD.order (hq.embed hs w)) (hJ.embed hD.order (hq.embed hs w))
  obtain ⟨K,_,_,_,_,_,hins,y,B',W,S,N,hy,hmap,hrange⟩ := hJ.insertion_compact hD hd hC
  obtain ⟨U0,hU0,_⟩ := ground_sequences w hw
  obtain ⟨T,ht,hTU,hK,hfin⟩ := hmap.binaryMap.tree hrange
    (hJ.embed_sequences hD.order hw' (hq.embed_sequences hs hw hU0))
  obtain ⟨V,E,htrace,hE,hc,hcap⟩ := st.compact_across_trace ho hb hg hl c tr back hw hU0 hTU hfin hB
  have real (z : hq.Extension hs.preorder) (f : hg.Extension ho.preorder)
      (h : GroundRealTrace hq hs hg ho w z f) (i : M) (hi : belongs i w) (j : M) (hj : belongs j w) :
      graphAt (hJ.embed hD.order z) (hJ.embed hD.order (hq.embed hs i))
        (hJ.embed hD.order (hq.embed hs j)) ↔ graphAt f (hg.embed ho i) (hg.embed ho j) :=
    (hJ.embed_graph hD.order z _ _).trans (h.2.2 _ hi _ hj)
  refine ⟨E,fun _ hx => ((hE _).mp hx).1,hc,?_,?_⟩
  · intro x hx
    obtain ⟨g,hg',hold⟩ := hJ.labelListBound_proved hD d C y B' W S N K hy hmap hrange
    obtain ⟨Y,hY,hlist⟩ := hcap x hx g hg'
    obtain ⟨z,hz,hz'⟩ := hold Y hY
    obtain ⟨f,hf,_⟩ := pr.lift_real ho hs hg hz
    have bound := hlist.bound c k hw hC hB hK ht htrace hE hfin hx hf.2.1 (real z f hf) hz'
    obtain ⟨n,hn,_⟩ := k.omega.1.1
    exact ⟨f,⟨z,hf⟩,n,hn,fun i hi _ => bound i hi⟩
  · intro Y hY
    obtain ⟨z,hz,hzf,_,f,hf,hzf'⟩ := hins Y hY
    obtain ⟨x,hx,_⟩ := pr.lift_real ho hs hg hzf
    obtain ⟨y',hy',he⟩ := htrace.lift_branch c k (tr.trans (st.lift_checked_trace ho hb hg))
      hw hC hB hK hE hf
    exact ⟨z,hz,x,hx,y',hy',c.lift_le k hx.2.1 ((hB _).mp ((hE _).mp hy').1) (real z x hx) he hzf'⟩

end Michael.Internal
