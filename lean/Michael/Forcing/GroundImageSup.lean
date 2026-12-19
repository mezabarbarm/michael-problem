module

public import Michael.Forcing.GroundRankBounds

/-! # Suprema of internal images of ordinal-valued functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundImageSup (R C δ : M) : Prop :=
  ∃ S, groundGraphImage R C S ∧ unionSet δ S

def groundImageSupF (R C δ : Fin n) : Code n :=
  exQ (groundGraphImageF R.castSucc C.castSucc (Fin.last n) ⊓
    unionSetF δ.castSucc (Fin.last n))

theorem realize_groundImageSup (R C δ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundImageSupF R C δ).Realize e v ↔ groundImageSup (v R) (v C) (v δ) := by
  simp only [groundImageSupF,groundImageSup,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundGraphImage,realize_unionSet,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {R C D B κ δ γ α : M}

theorem ground_image_sup (hf : functionGraph R B κ) (hC : isSubset C B) :
    ∃! δ, groundImageSup R C δ := by
  obtain ⟨S,hS,hu⟩ := ground_graph_image hf hC
  obtain ⟨δ,hδ⟩ := ground_union S
  refine ⟨δ,⟨S,hS,hδ⟩,?_⟩
  rintro γ ⟨T,hT,hγ⟩
  obtain rfl := hu T hT
  exact extensionality fun x => (hγ x).trans (hδ x).symm

omit [M ⊨ ZFC.theory] in
theorem groundImageSup.mem_iff (h : groundImageSup R C δ) (x : M) :
    belongs x δ ↔ ∃ z, belongs z C ∧ ∃ α, graphAt R z α ∧ belongs x α := by
  obtain ⟨S,hS,hδ⟩ := h
  constructor
  · intro hx
    obtain ⟨α,hα,hxα⟩ := (hδ x).mp hx
    obtain ⟨z,hz,hzα⟩ := (hS α).mp hα
    exact ⟨z,hz,α,hzα,hxα⟩
  · rintro ⟨z,hz,α,hzα,hxα⟩
    exact (hδ x).mpr ⟨α,(hS α).mpr ⟨z,hz,hzα⟩,hxα⟩

omit [M ⊨ ZFC.theory] in
theorem groundImageSup.upper (h : groundImageSup R C δ)
    {z α : M} (hz : belongs z C) (hzα : graphAt R z α) : isSubset α δ :=
  fun x hx => (h.mem_iff x).mpr ⟨z,hz,α,hzα,hx⟩

omit [M ⊨ ZFC.theory] in
theorem groundImageSup.least (h : groundImageSup R C δ)
    (ha : ∀ z α, belongs z C → graphAt R z α → isSubset α γ) : isSubset δ γ := by
  intro x hx
  obtain ⟨z,hz,α,hzα,hxα⟩ := (h.mem_iff x).mp hx
  exact ha z α hz hzα x hxα

omit [M ⊨ ZFC.theory] in
theorem groundImageSup.ordinal (h : groundImageSup R C δ)
    (ho : ∀ z α, belongs z C → graphAt R z α → ordinalSet α) : ordinalSet δ := by
  constructor
  · intro x hx y hy
    obtain ⟨z,hz,α,hzα,hxα⟩ := (h.mem_iff x).mp hx
    exact (h.mem_iff y).mpr ⟨z,hz,α,hzα,(ho z α hz hzα).1 x hxα y hy⟩
  · intro x hx
    obtain ⟨z,hz,α,hzα,hxα⟩ := (h.mem_iff x).mp hx
    exact (ho z α hz hzα).2 x hxα

omit [M ⊨ ZFC.theory] in
theorem groundImageSup.mono (h : groundImageSup R C δ) (h' : groundImageSup R D γ)
    (hCD : isSubset C D) : isSubset δ γ :=
  h.least (fun z _ hz hzα => h'.upper (hCD z hz) hzα)

theorem groundImageSup.bounded (h : groundImageSup R C δ) (hκ : ordinalSet κ)
    (hf : functionGraph R B κ) (hCB : isSubset C B) (hα : belongs α κ)
    (hb : ∀ z β, belongs z C → graphAt R z β → isSubset β α) : belongs δ κ := by
  have hd := h.ordinal (fun z β hz hzβ => hκ.member (hf.value (hCB z hz) hzβ))
  exact hd.subset_mem (hκ.member hα) hκ (h.least hb) hα

theorem groundImageSup.singleton (hf : functionGraph R B κ)
    {z : M} (hs : singletonSet C z) (hz : belongs z B) (hzα : graphAt R z α) :
    groundImageSup R C α := by
  have hCB : isSubset C B := fun y hy => ((hs y).mp hy).symm ▸ hz
  obtain ⟨δ,hδ,_⟩ := ground_image_sup hf hCB
  have hαδ := hδ.upper ((hs z).mpr rfl) hzα
  have hδα : isSubset δ α := hδ.least (by
    intro y β hy hyβ
    obtain rfl := (hs y).mp hy
    obtain rfl := hf.single hz hyβ hzα
    exact fun _ hx => hx)
  have he : δ = α := extensionality fun x => ⟨hδα x,hαδ x⟩
  exact he ▸ hδ

end Michael.Internal
