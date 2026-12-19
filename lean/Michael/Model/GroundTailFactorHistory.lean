module

public import Michael.Forcing.GroundTailFactorSuccessor
public import Michael.Model.GroundSumRelativeLaver

/-!
# Laver at the base and at successors in any actual Michael tail

The base is the directed generic itself. At the next stage we use
the actual quotient by the intermediate generic, for *all* tables
in the extension. Only the full order is assumed to supply masters.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T C κ K w W I i j γ Y t : M}

theorem GroundFactor.history_self_laver (h : GroundFactor hg ho π S L Q Z)
    (hγl : groundLayer T C w γ P R) (hl : groundLayer T C w γ S L)
    (hπ : groundHistoryProjection π S P γ) : groundLaver Q Z (hg.embed ho w) := by
  let _ := hg.zfc ho
  obtain ⟨rfl,rfl⟩ := hγl.unique hl
  have e {x p : M} (hxp : graphAt π x p) : p = x := by
    have hx := ((hγl.1 x).mp ((show functionOn π P from ⟨P,hπ.1⟩).domain hxp)).1.1
    exact (hπ.2 _ _ hxp).unique hx ⟨hx,fun _ a => a⟩
  have all {x y} (hx : belongs x Q) (hy : belongs y Q) : groundCompatible Z x y := by
    obtain ⟨s,p,hsp,hp,rfl⟩ := (h.carrier _).mp hx
    obtain ⟨d,a,hda,ha,rfl⟩ := (h.carrier _).mp hy
    obtain rfl := e hsp
    obtain rfl := e hda
    obtain ⟨r,hr,hrs,hrd⟩ := hg.directed hp ha
    obtain ⟨p,_,hrp,_⟩ := hπ.1.2 _ (hg.domain hr)
    have hrQ := h.active.mpr ⟨p,(e hrp).symm ▸ hr,hrp⟩
    exact ⟨_,h.up hrQ hrs,h.up hrQ hrd⟩
  intro p hp B V hd _ f hf
  have hpp := h.preorder.1 _ hp
  refine ⟨p,hpp,?_⟩
  intro k hk a ha D hD
  obtain ⟨r,y,hr,hy⟩ := (hd k hk).2 p hpp
  have hs : singletonSet D y := by
    intro z
    constructor
    · intro hz
      obtain ⟨s,hs⟩ := (hD z).mp hz
      exact (hd k hk).1 _ _ _ _ hs hy
        (all (h.preorder.2.1 _ _ hs.1).1 (h.preorder.2.1 _ _ hr).1)
    · rintro rfl
      exact (hD _).mpr ⟨r,hy⟩
  exact hs.embed_nonempty (hf.2.1 k a ha)

variable [Countable M] {X : M}

theorem groundSumIteration.factor_laver_step (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply X Y w)
    (hi : belongs i κ) (hj : isSuccessor i j) (hγ : ordinalSet γ) (hγi : isSubset γ i)
    (hγl : groundLayer T C w γ P R) (hl : groundLayer T C w j S L)
    (hπ : groundHistoryProjection π S P γ) (k : GroundFactor hg ho π S L Q Z)
    (ih : ∀ (A B σ : M) (Q' Z' : hg.Extension ho.preorder),
      groundLayer T C w i A B → groundHistoryProjection σ A P γ → GroundFactor hg ho σ A B Q' Z' →
      groundLaver Q' Z' (hg.embed ho w)) :
    groundLaver Q Z (hg.embed ho w) := by
  obtain ⟨A,B,c,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hi
  have hκ := hs.second.cardinal.1
  have ht := (hκ.member hi).1
  have hiκ := hκ.1 i hi
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  have hjκ : isSubset j κ := by
    intro a ha
    rcases (hj a).mp ha with ha|rfl
    · exact hiκ a ha
    · exact hi
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 hf.histories hij
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hf.histories hγl.1 hγi
  have hτp := hτ.projection hs.omega hs.alphabet h.1 hjκ hij ht hl.1 hf.histories hl.2 hf.relation
  have hσp := hσ.projection hs.omega hs.alphabet h.1 hiκ hγi hγ.1 hf.histories hγl.1 hf.relation hγl.2
  have onto (p : M) (hp : belongs p P) : ∃ x, graphAt σ x p := by
    obtain ⟨x,⟨hx,hr,_,_⟩,_⟩ := ((hγl.1 _).mp hp).extend hs.omega hs.alphabet hiκ hγi
    exact ⟨x,(hσ.at_iff hf.histories ((hf.histories x).mpr hx) p).mpr hr⟩
  obtain ⟨Q',Z',f⟩ := hσp.factor hf.order.preorder hg ho
  have hprev := ih A B σ Q' Z' ⟨hf.histories,hf.relation⟩ hσ f
  apply f.compose_laver k hτp (fun _ _ _ ht hp => hπ.compose_at hl.1 hτ hσ ht hp)
    hf.order onto hs.omega hprev
  intro H hH _
  obtain ⟨U,D,E,m,Y',e,g,_,hT,hA,hstep,hstage⟩ := h.stage hi hf
  obtain ⟨V,hv⟩ := hstage.two_step hs.omega ht hj hs.alphabet.1 hA h.1.1 hT
    hf.histories hf.relation hl.1 hl.2 hf.order.preorder k.order hτ hτp
  apply hv.factor_laver hH hf.order
  let _ := hH.zfc hf.order
  have hma := hf.proj.masters h.2.2.2.2.2.preorder hf.onto hm
  have hk := hH.first_of_capture hf.order hs.omega hs.first
    (hma.countable_capture hf.order.preorder hs.omega hs.first)
  obtain ⟨ho',_,_,hc⟩ := hH.sum_step hf.order hstage.1 hstep
  exact hc.laver (hH.embed_omega hf.order hs.omega) hk ho'

end Michael.Internal
