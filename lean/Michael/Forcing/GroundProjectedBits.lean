module

public import Michael.Forcing.GroundBitValues
public import Michael.Forcing.GroundRealAbsolute

/-! # Reading prefix bit tables inside the final extension -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b F X V : M} {G : Set M}

theorem GroundGeneric.projected_value (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hf : GroundProjection F P R Q S) :
    ∃ H : hg.Extension ho.preorder, ∀ u, belongs u H ↔
      ∃ q, (∃ p ∈ G, graphAt F p q) ∧ u = hg.embed ho q := by
  let _ := hg.zfc ho
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  have hJP : isSubset J (hg.embed ho P) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := (hJ u).mp hu
    exact (hg.embed_mem ho p P).mpr (hg.domain hp)
  obtain ⟨H,hH,_⟩ := ground_graph_image (hg.embed_function ho hf.graph) hJP
  refine ⟨H,fun u => ?_⟩
  constructor
  · intro hu
    obtain ⟨v,hv,hvu⟩ := (hH u).mp hu
    obtain ⟨p,hp,rfl⟩ := (hJ v).mp hv
    obtain ⟨p',q,hpq,he,rfl⟩ := (hg.graph_embed_iff ho F _ u).mp hvu
    obtain rfl := hg.embed_injective ho he
    exact ⟨q,⟨p,hp,hpq⟩,rfl⟩
  · rintro ⟨q,⟨p,hp,hpq⟩,rfl⟩
    exact (hH _).mpr ⟨hg.embed ho p,(hJ _).mpr ⟨p,hp,rfl⟩,
      (hg.embed_graph ho F p q).mpr hpq⟩

theorem GroundGeneric.read_bits_at (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) {J : Set M}
    {H Y : hg.Extension ho.preorder}
    (hH : ∀ u, belongs u H ↔ ∃ p ∈ J, u = hg.embed ho p)
    (hY : groundReadBits (hg.embed ho X) H (hg.embed ho V) Y)
    {a : M} (ha : belongs a X) :
    belongs (hg.embed ho a) Y ↔ ∃ D, graphAt V a D ∧ ∃ p ∈ J, belongs p D := by
  rw [hY]
  constructor
  · rintro ⟨_,D,hD,p,hp,hpD⟩
    obtain ⟨a',d,had,he,rfl⟩ := (hg.graph_embed_iff ho V _ D).mp hD
    obtain rfl := hg.embed_injective ho he
    obtain ⟨p,hp0,rfl⟩ := (hH p).mp hp
    exact ⟨d,had,p,hp0,(hg.embed_mem ho p d).mp hpD⟩
  · rintro ⟨D,haD,p,hp,hpD⟩
    exact ⟨(hg.embed_mem ho a X).mpr ha,hg.embed ho D,(hg.embed_graph ho V a D).mpr haD,
      hg.embed ho p,(hH _).mpr ⟨p,hp,rfl⟩,(hg.embed_mem ho p D).mpr hpD⟩

theorem GroundGeneric.projected_bits (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b)
    (hf : GroundProjection F P R Q S) :
    ∃ H : hg.Extension ho.preorder,
      (∀ u, belongs u H ↔ ∃ q, (∃ p ∈ G, graphAt F p q) ∧ u = hg.embed ho q) ∧
      ∀ V : M, ∃ Y : hg.Extension ho.preorder,
        groundReadBits (hg.embed ho X) H (hg.embed ho V) Y ∧
        ∃ Z : (hg.project ho.preorder hf).Extension hs.preorder,
          isSubset Z ((hg.project ho.preorder hf).embed hs X) ∧
          ∀ a, belongs a X →
            (belongs (hg.embed ho a) Y ↔ belongs ((hg.project ho.preorder hf).embed hs a) Z) := by
  let _ := hg.zfc ho
  let hq := hg.project ho.preorder hf
  let _ := hq.zfc hs
  obtain ⟨H,hH⟩ := hg.projected_value ho hf
  obtain ⟨J,hJ⟩ := hq.generic_value hs
  refine ⟨H,hH,?_⟩
  intro V
  obtain ⟨Y,hY,_⟩ := ground_read_bits (hg.embed ho X) H (hg.embed ho V)
  obtain ⟨Z,hZ,_⟩ := ground_read_bits (hq.embed hs X) J (hq.embed hs V)
  refine ⟨Y,hY,Z,fun z hz => ((hZ z).mp hz).1,?_⟩
  intro a ha
  exact (hg.read_bits_at ho hH hY ha).trans (hq.read_bits_at hs hJ hZ ha).symm

end Michael.Internal
