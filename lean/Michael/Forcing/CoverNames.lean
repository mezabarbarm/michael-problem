module

public import Michael.Forcing.FiniteFamilies
public import Michael.Forcing.FunctionSelection
public import Michael.Forcing.RealNormalization

/-! Covers and finite subcovers expressed with all elements of the Boolean model. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def pointCovered (F x : BVSet.{0,0} C) : C :=
  ⨆ U : BVSet.{0,0} C,(U ∈ᴮ F) ⊓ (x ∈ᴮ U)

theorem pointCovered_extensional (F : BVSet.{0,0} C) : Extensional (pointCovered F) := by
  intro x y
  unfold pointCovered
  rw [inf_iSup_eq]
  apply iSup_mono
  intro U
  exact le_inf (inf_le_right.trans inf_le_left)
    ((inf_le_inf le_rfl inf_le_right).trans (mem_congr_left _ _ _))

noncomputable def coversValue (K F : BVSet.{0,0} C) : C :=
  ⨅ x : BVSet.{0,0} C,(x ∈ᴮ K) ⇨ pointCovered F x

theorem coversValue_quotient (J : Order.Ideal C) [J.IsPrime] (K F : BVSet.{0,0} C) :
    covers (quotientName J K) (quotientName J F) ↔ coversValue K F ∉ J := by
  constructor
  · intro h hc
    have hn : (coversValue K F)ᶜ ∉ J := by
      intro hn
      have ht := Order.Ideal.sup_mem hc hn
      rw [sup_compl_eq_top] at ht
      exact (inferInstance : J.IsPrime).toIsProper.top_notMem ht
    have hex : (coversValue K F)ᶜ =
        ⨆ x : BVSet.{0,0} C,(x ∈ᴮ K) ⊓ (pointCovered F x)ᶜ := by
      simp only [coversValue,compl_iInf,himp_eq,compl_sup,compl_compl]
      exact iSup_congr fun _ => inf_comm _ _
    have hφ : Extensional (fun x : BVSet.{0,0} C => (x ∈ᴮ K) ⊓ (pointCovered F x)ᶜ) := by
      intro x y
      exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left _ _ _))
        ((inf_le_inf le_rfl inf_le_right).trans
          (extensional_compl (pointCovered_extensional F) x y))
    obtain ⟨x,hx⟩ := exists_maximum_of_extensional _ hφ
    rw [hex,← hx] at hn
    obtain ⟨hxK,hnot⟩ := (accepted_inf J).mp hn
    obtain ⟨U,hUF,hxU⟩ := h (quotientName J x) ((belongs_quotientName J x K).mpr hxK)
    obtain ⟨U,rfl⟩ := quotientName_surjective J U
    have hpos : pointCovered F x ∉ J := fun hp =>
      accepted_meet J ((belongs_quotientName J U F).mp hUF)
        ((belongs_quotientName J x U).mp hxU)
        (J.lower (le_iSup (fun U : BVSet.{0,0} C => (U ∈ᴮ F) ⊓ (x ∈ᴮ U)) U) hp)
    have hb := accepted_meet J hpos hnot
    rw [inf_compl_eq_bot] at hb
    exact hb J.bot_mem
  · intro h x hx
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    have he : Extensional (fun U : BVSet.{0,0} C => (U ∈ᴮ F) ⊓ (x ∈ᴮ U)) := by
      intro U V
      exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left _ _ _))
        ((inf_le_inf le_rfl inf_le_right).trans (mem_congr_right _ _ _))
    obtain ⟨U,hU⟩ := exists_maximum_of_extensional _ he
    have hb : coversValue K F ⊓ (x ∈ᴮ K) ≤ (U ∈ᴮ F) ⊓ (x ∈ᴮ U) := by
      rw [hU]
      exact (inf_le_inf (iInf_le _ x) le_rfl).trans himp_inf_le
    have ha : (U ∈ᴮ F) ⊓ (x ∈ᴮ U) ∉ J := fun hn =>
      accepted_meet J h ((belongs_quotientName J x K).mp hx) (J.lower hb hn)
    obtain ⟨hUF,hxU⟩ := (accepted_inf J).mp ha
    exact ⟨quotientName J U,(belongs_quotientName J U F).mpr hUF,
      (belongs_quotientName J x U).mpr hxU⟩

end Michael.Forcing
