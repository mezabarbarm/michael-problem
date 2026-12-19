module

public import Michael.Forcing.GroundSmallCovers

/-! # Enumerating a minimal-sized product cover in the ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {μ κ X B P F S : M}

theorem ground_cover_enumeration (hκ : groundHartogs μ κ) (hP : cartesian P X B)
    (hne : ∃ p, belongs p P) (hSF : isSubset S F) (hSκ : embeds S κ) (hc : covers P S)
    (hbad : ∀ E, isSubset E F → embeds E μ → ¬covers P E) :
    ∃ V, surjectiveGraph V κ S ∧ ∀ α, belongs α κ → ¬groundIndexedTube V α X B := by
  have hSne : ∃ U, belongs U S := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨U,hU,_⟩ := hc p hp
    exact ⟨U,hU⟩
  obtain ⟨V,hV⟩ := hSκ.enumeration hSne
  refine ⟨V,hV,fun α hα hcover => ?_⟩
  have hακ : isSubset α κ := hκ.cardinal.1.1 α hα
  obtain ⟨E,hE,_⟩ := ground_graph_image hV.1 hακ
  have hES : isSubset E S := hE.subset hV.1 hακ
  have hEμ : embeds E μ := (hE.embeds hV.1 hακ).trans
    ((hκ.mem_iff (hκ.cardinal.1.member hα)).mp hα)
  apply hbad E (fun U hU => hSF U (hES U hU)) hEμ
  intro p hp
  obtain ⟨x,hx,f,hf,hpair⟩ := (hP p).mp hp
  obtain ⟨i,hi,U,hiU,hUxf⟩ := hcover x hx f hf
  exact ⟨U,(hE U).mpr ⟨i,hi,hiU⟩,(graphAt_iff hpair U).mp hUxf⟩

end Michael.Internal
