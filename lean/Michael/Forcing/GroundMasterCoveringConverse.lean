module

public import Michael.Forcing.GroundQuotientSupport
public import Michael.Forcing.GroundUniformize
public import Michael.Forcing.GroundImageCardinality
public import Michael.Forcing.GroundFactorGeneric
public import Michael.Forcing.GroundBitValues

/-! # Countable covering is enough for supply of masters for fixed tests -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b w : M}

theorem forcingOrder.masters_of_covering (ho : forcingOrder P R b)
    (hcov : ∀ (G : Set M) (hg : GroundGeneric P R G)
      (A : hg.Extension ho.preorder),
        isSubset A (hg.embed ho P) → embeds A (hg.embed ho w) →
        ∃ U, embeds U w ∧ isSubset A (hg.embed ho U)) :
    groundMasterSupply P R w := by
  intro p hp E hE hd
  obtain ⟨G,hpG,hg⟩ := exists_groundGeneric ho.preorder hp
  let _ := hg.zfc ho
  obtain ⟨H,hH⟩ := hg.generic_value ho
  obtain ⟨F,hF,hf⟩ := ground_uniformize (hg.embed ho E)
    (belongsF 2 0 ⊓ belongsF 2 1) ![H] (by
      intro u hu
      obtain ⟨D,hD,rfl⟩ := (hg.belongs_embed_iff ho u E).mp hu
      obtain ⟨d,hdG,hdD⟩ := hg.meet D (hd D hD)
      exact ⟨hg.embed ho d,by
        simp only [BoundedFormula.realize_inf,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]
        exact ⟨(hH _).mpr ⟨d,hdG,rfl⟩,(hg.embed_mem ho d D).mpr hdD⟩⟩)
  have hf' (u d : hg.Extension ho.preorder) (he : graphAt F u d) :
      belongs d H ∧ belongs d u := by
    have h := hf u d he
    simp only [BoundedFormula.realize_inf,realize_belongs] at h
    exact h
  obtain ⟨B,hB⟩ := hF
  obtain ⟨A,hA,_⟩ := ground_graph_image hB (fun _ h => h)
  have hAP : isSubset A (hg.embed ho P) := by
    intro d hd'
    obtain ⟨D,_,he⟩ := (hA d).mp hd'
    obtain ⟨x,hx,rfl⟩ := (hH d).mp (hf' D d he).1
    exact (hg.embed_mem ho x P).mpr (hg.domain hx)
  obtain ⟨U,hU,hAU⟩ := hcov G hg A hAP
    ((hA.embeds hB (fun _ h => h)).trans (hg.embed_embeds ho hE))
  obtain ⟨J,hJ⟩ := ho.filter_name
  let φ : Code 3 := allQ (impQ (belongsF 3 0) (exQ
    (belongsF 4 1 ⊓ (belongsF 4 2 ⊓ belongsF 4 3))))
  let v : Fin 3 → GroundName P := ![ho.check E,ho.check U,J]
  have hv (G' : Set M) (h' : GroundGeneric P R G') :
      φ.Realize default (h'.interpret ho.preorder ∘ v) ↔
        ∀ D, belongs D (h'.embed ho E) → ∃ d, belongs d (h'.embed ho U) ∧
          belongs d (h'.interpret ho.preorder J) ∧ belongs d D := by
    simp only [φ,allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs]
    rfl
  obtain ⟨z,hzG,hz⟩ := (hg.truth ho.preorder φ v).mp ((hv G hg).mpr (by
    intro u hu
    obtain ⟨d,_,hud,_⟩ := hB.2 u hu
    have ⟨hdH,hdD⟩ := hf' u d hud
    obtain ⟨x,hx,rfl⟩ := (hH d).mp hdH
    exact ⟨_,hAU _ ((hA _).mpr ⟨u,hu,hud⟩),(hJ G hg x).mpr hx,hdD⟩))
  obtain ⟨q,hqG,hqp,hqz⟩ := hg.directed hpG hzG
  refine ⟨q,U,hqp,hU,?_⟩
  intro D hDE r hr
  obtain ⟨G',hrG,h'⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hr).1
  have hzG' := h'.upward hrG (ho.2.2.1 _ _ _ hr hqz)
  obtain ⟨d,hdU,hdJ,hdD⟩ := (hv G' h').mp ((h'.truth ho.preorder φ v).mpr ⟨z,hzG',hz⟩)
    _ ((h'.embed_mem ho D E).mpr hDE)
  obtain ⟨d',hdu,rfl⟩ := (h'.belongs_embed_iff ho d U).mp hdU
  obtain ⟨x,_,hxr,hxd⟩ := h'.directed hrG ((hJ G' h' d').mp hdJ)
  exact ⟨d',hdu,(h'.embed_mem ho d' D).mp hdD,x,hxr,hxd⟩

end Michael.Internal
