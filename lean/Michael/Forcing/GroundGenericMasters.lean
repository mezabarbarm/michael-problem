module

public import Michael.Forcing.GroundProjectedMasters
public import Michael.Forcing.GroundCapturedFunctions

/-! # Master conditions belonging to a prescribed generic filter -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R p E w : M} {G : Set M}

theorem GroundGeneric.master_below (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hm : groundMasterSupply P R w) (hp : p ∈ G)
    (hE : embeds E w) (hden : groundDenseFamily P R E) :
    ∃ q ∈ G, graphAt R q p ∧ ∃ U, embeds U w ∧ groundMaster R U E q := by
  obtain ⟨D,hD⟩ := ground_separate P (graphAtF 0 4 1 ⊓
    exQ (embedsF 5 3 ⊓ groundMasterF 0 5 2 4)) ![R,p,E,w]
  have hd (q : M) : belongs q D ↔ belongs q P ∧ graphAt R q p ∧
      ∃ U, embeds U w ∧ groundMaster R U E q := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_embeds,realize_groundMaster]
    rfl
  obtain ⟨q,hq,hqD⟩ := hg.local_meet ho hp D (by
    intro r hr hrp
    obtain ⟨q,U,hqr,hU,hmaster⟩ := hm r hr E hE hden
    exact ⟨q,hqr,(hd q).mpr ⟨(ho.2.1 _ _ hqr).1,
      ho.2.2 _ _ _ hqr hrp,U,hU,hmaster⟩⟩)
  exact ⟨q,hq,((hd q).mp hqD).2⟩

end Michael.Internal
