module

public import Michael.Forcing.GroundRelativeLaverPredensityTests
public import Michael.Forcing.GroundRelativeLaverMaster

/-! # A master in the original order remains a master for the new hull -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}

variable [Countable M]

theorem groundFactorHull.new_master (h : groundFactorHull hg ho S E Q Z U)
    (f : GroundFactor hg ho π S L Q Z) (ht : groundFactorTests R S L π E)
    (hm : groundMasterOn S L E p) :
    groundMasterOn Q Z U (hg.embed ho p) := by
  let _ := hg.zfc ho
  let _ : Countable (hg.Extension ho.preorder) := (hg.interpret_surjective ho.preorder).countable
  intro D' hD' hd' u hup
  obtain ⟨J,hJe,hJ⟩ := h.names D' hD' hd'
  obtain ⟨⟨D,hde,hD⟩,hselect⟩ := ht J hJe
  have dense : groundDense S L D := by
    refine ⟨fun _ e => ((hD _).mp e).1,?_⟩
    intro r hr
    by_cases hh : ∃ s y, graphAt L s r ∧ groundFactorMark R L π J s y
    · obtain ⟨s,y,hsr,hy⟩ := hh
      exact ⟨s,(hD _).mpr ⟨(f.order.2.1 _ _ hsr).1,.inl ⟨y,hy⟩⟩,hsr⟩
    · exact ⟨r,(hD _).mpr ⟨hr,.inr hh⟩,f.order.1 _ hr⟩
  obtain ⟨I,hui,hi⟩ := exists_groundGeneric f.preorder (f.preorder.2.1 _ _ hup).1
  obtain ⟨H,hH,hG,rfl⟩ := f.recover hi
  obtain ⟨z,hz,he⟩ := hi.upward hui hup
  obtain rfl := hg.embed_injective ho he
  obtain ⟨r,hr,hre,hrD⟩ := hm.meet_test f.order hde dense hH hz
  have hri : hg.embed ho r ∈ hg.embed ho '' H := ⟨r,hr,rfl⟩
  have hrQ := hi.domain hri
  have hit : ∃ y, groundFactorMark R L π J r y := by
    rcases ((hD r).mp hrD).2 with hh|hn
    · exact hh
    obtain ⟨v,hv,hvr⟩ := hd'.2 _ hrQ
    obtain ⟨v,c,hvc,hc,rfl⟩ := (f.carrier _).mp (hd'.1 _ hv)
    obtain ⟨d,hd,hvd⟩ := (hJ v (f.order.2.1 _ _ (f.down hvr)).1).mp hv
    obtain ⟨a,_,hac,had⟩ := hg.directed hc hd
    obtain ⟨s,hsv,hsa⟩ := f.projection.lift hvc hac
    exact (hn ⟨s,v,f.order.2.2 _ _ _ hsv (f.down hvr),hsv,a,hsa,d,hvd,had⟩).elim
  obtain ⟨y,hye,hry,c,hrc,d,hyd,hcd⟩ := hselect r hre hit
  have hc : c ∈ G := hG ▸ (show c ∈ {c | ∃ x ∈ H, graphAt π x c} from ⟨r,hr,hrc⟩)
  have hy := (f.order.2.1 _ _ hry).2
  have hyi := hi.upward hri (f.up hrQ hry)
  obtain ⟨t,_,htu,hty⟩ := hi.directed hui hyi
  exact ⟨_,(h.points y hy).mp hye,(hJ _ hy).mpr ⟨d,hg.upward hc hcd,hyd⟩,t,htu,hty⟩

end Michael.Internal
