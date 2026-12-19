module

public import Michael.Model.GroundMichaelAssemblyPost
public import Michael.Ultra.GroundSlowTail
public import Michael.Ultra.GroundUltraGenericRequests

/-! # The second compact conclusion at a genuine ultrafilter component

The uniform bound on selectors refers to the generic rows before
forcing with the tail. The compact set itself is constructed *after*
that forcing, so no absoluteness for new branches is assumed. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t Q Z q π A L b F w : M} {G H : Set M}

def GroundGeneric.ultraReady (hg : GroundGeneric P R G) (ho : forcingOrder P R t) (w : M) :
    Prop :=
  let W := hg.embed ho w
  let Old := hg.ultraOld ho w
  ∃ B E F D C, groundSlowLayout W B E F D C ∧ functionGraph C W W ∧
    groundSlowRequests W E Old ∧ groundSlowUniform W E F D C Old

theorem GroundProjection.slow_at_ultra
    (pr : GroundProjection π P R Q Z) (st : GroundProjection F P R A L)
    (onto : surjectiveGraph F P A)
    (ho : forcingOrder P R t) (hs : forcingOrder Q Z q) (hb : forcingOrder A L b)
    (hg : GroundGeneric P R G) (hw : omegaSet w)
    (hl : (hg.project ho.preorder st).hasFactorLaver hb F P R w) :
    let hq := hg.project ho.preorder pr
    let _ := hq.zfc hs
    ∀ {D J m : hq.Extension hs.preorder} {U : Set (hq.Extension hs.preorder)}
      (hD : forcingOrder D J m) (hJ : GroundGeneric D J U),
      hJ.ultraReady hD (hq.embed hs w) →
      GroundTailTrace (hJ.embed hD ∘ hq.embed hs) ((hg.project ho.preorder st).embed hb) →
      GroundTailTrace ((hg.project ho.preorder st).embed hb) (hJ.embed hD ∘ hq.embed hs) →
      ∀ {B : hg.Extension ho.preorder}, baireSpace B (hg.embed ho w) →
        groundSlowConclusion (hg.embed ho w) B (fun y => ∃ z, GroundRealTrace hq hs hg ho w z y) := by
  intro hq hM D J m U hD hJ hr tr back B hB
  let _ : Countable (hq.Extension hs.preorder) := (hq.interpret_surjective hs.preorder).countable
  let _ := hg.zfc ho
  let _ := hJ.zfc hD
  let _ : Countable (hJ.Extension hD.preorder) := (hJ.interpret_surjective hD.preorder).countable
  have hw' := hq.embed_omega hs hw
  let a := hJ.embed hD ∘ hq.embed hs
  let k := (hq.tail_check hs hw).comp (hJ.tail_check hD hw')
  obtain ⟨Q',Z',o',g',hL,htr,hback⟩ := st.actual_ultra_tail onto ho hb hg hw hl k back tr
  let _ := g'.zfc o'
  let e := g'.embed o' ∘ a
  let c := k.comp (g'.tail_check o' k.omega)
  let Old := fun x => ∃ f, hJ.ultraOld hD (hq.embed hs w) f ∧ x = g'.embed o' f
  obtain ⟨X,hX,_⟩ := ground_functions (e w) (e w)
  obtain ⟨B₀,E₀,F₀,H₀,C₀,h0,h1,h2,h3⟩ := hr
  have hslow : groundSlowConclusion (e w) X Old :=
    g'.slow_compact_after_laver o' k.omega h0 h1 h2 h3 hL hX
  obtain ⟨U0,hU0,_⟩ := ground_sequences w hw
  have hU := g'.embed_sequences o' k.omega
    (hJ.embed_sequences hD hw' (hq.embed_sequences hs hw hU0))
  have real (z : hq.Extension hs.preorder) (f : hg.Extension ho.preorder)
      (h : GroundRealTrace hq hs hg ho w z f) :
      groundCheckedReal e (hg.embed ho) w (g'.embed o' (hJ.embed hD z)) f :=
    ⟨g'.embed_function o' (hJ.embed_function hD h.1),h.2.1,
      fun i hi j hj => (g'.embed_graph o' _ _ _).trans
        ((hJ.embed_graph hD _ _ _).trans (h.2.2 i hi j hj))⟩
  refine htr.slow_conclusion hback c (hg.tail_check ho hw) hw hU hX hB ?_ ?_ hslow
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨f,hf,_⟩ := pr.lift_real ho hs hg hz
    exact ⟨f,⟨z,hf⟩,real z f hf⟩
  · rintro y ⟨z,hz⟩
    exact ⟨_,⟨_,⟨z,hz.1,rfl⟩,rfl⟩,real z y hz⟩

end Michael.Internal
