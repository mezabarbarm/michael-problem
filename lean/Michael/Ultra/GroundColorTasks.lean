module

public import Michael.Ultra.GroundSlim
public import Michael.Forcing.GroundCurriedFunctions

/-! # Internal coding of all color tasks by subsets of ω -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w W B C c h f p : M}

def groundColorTask (Ω w c h f : M) : Prop :=
  functionGraph h w w ∧ functionOn c Ω ∧
    (∀ e x, graphAt c e x → groundColorVector w h x) ∧ groundWidth w f

def groundColorTaskF (Ω w c h f : Fin n) : Code n :=
  let z := fun i : Fin n => i.castSucc.castSucc
  functionGraphF h w w ⊓ (functionOnF c Ω ⊓
    (allQ (allQ (impQ (graphAtF (z c) (Fin.last n).castSucc (Fin.last (n+1)))
      (groundColorVectorF (z w) (z h) (Fin.last (n+1))))) ⊓ groundWidthF w f))

theorem realize_groundColorTask (Ω w c h f : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorTaskF Ω w c h f).Realize e z ↔
      groundColorTask (z Ω) (z w) (z c) (z h) (z f) := by
  simp only [groundColorTaskF,groundColorTask,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_graphAt,
    realize_functionGraph,realize_functionOn,realize_groundColorVector,realize_groundWidth,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundColorCode (p c h f : M) : Prop :=
  ∃ t, pairCode p c t ∧ pairCode t h f

def groundColorCodeF (p c h f : Fin n) : Code n :=
  exQ (pairCodeF p.castSucc c.castSucc (Fin.last n) ⊓
    pairCodeF (Fin.last n) h.castSucc f.castSucc)

theorem realize_groundColorCode (p c h f : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorCodeF p c h f).Realize e z ↔
      groundColorCode (z p) (z c) (z h) (z f) := by
  simp only [groundColorCodeF,groundColorCode,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundColorCode.unique {c' h' f' : M} (h₁ : groundColorCode p c h f)
    (h₂ : groundColorCode p c' h' f') : c = c' ∧ h = h' ∧ f = f' := by
  obtain ⟨t,ht,ht'⟩ := h₁
  obtain ⟨s,hs,hs'⟩ := h₂
  obtain ⟨rfl,rfl⟩ := ht.inj hs
  exact ⟨rfl,ht'.inj hs'⟩

theorem groundFunctions.color_size (hw : omegaSet w) (hW : powerSet W w)
    (hΩ : embeds Ω w) (hB : groundFunctions B w w) (hC : groundFunctions C Ω B) :
    embeds C W := by
  obtain ⟨D,hD,_⟩ := ground_product Ω w
  obtain ⟨X,hX,_⟩ := ground_functions D w
  have hXW := hX.countable_code hw (hD.countable_of_countable hw hΩ (embeds.refl w))
    (embeds.refl w) hW
  let r := fun c U => functionGraph U D w ∧
    ∀ e, belongs e Ω → ∀ i, belongs i w → ∀ p, pairCode p e i → ∀ a,
      graphAt U p a ↔ groundSequenceDigit c e i a
  let φ : Code 5 := functionGraphF 4 0 1 ⊓ allQ (impQ (belongsF 5 2)
    (allQ (impQ (belongsF 6 1) (allQ (impQ (pairCodeF 7 5 6)
      (allQ (iffQ (graphAtF 4 7 8) (groundSequenceDigitF 3 5 6 8))))))))
  refine (ground_injection C X φ ![D,w,Ω] r ?_ ?_ (fun _ _ U h => (hX U).mpr h.1) ?_).trans hXW
  · intro c U
    simp only [φ,r,allQ,impQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_functionGraph,realize_belongs,
      realize_pairCode,realize_graphAt,realize_groundSequenceDigit]
    rfl
  · intro c hc
    obtain ⟨U,hU,hu⟩ := ((hC c).mp hc).uncurry hD (fun x => (hB x).mp)
    refine ⟨U,⟨hU,hu⟩,fun V hv => (show functionOn V D from ⟨w,hv.1⟩).ext ⟨w,hU⟩ ?_⟩
    intro p hp a
    obtain ⟨e,he,i,hi,hp⟩ := (hD p).mp hp
    exact (hv.2 e he i hi p hp a).trans (hu e he i hi p hp a).symm
  · intro c hc d hd U hcu hdu
    have hcf := (hC c).mp hc
    have hdf := (hC d).mp hd
    apply (show functionOn c Ω from ⟨B,hcf⟩).ext ⟨B,hdf⟩
    intro e he z
    obtain ⟨x,hx,hex,_⟩ := hcf.2 e he
    obtain ⟨y,hy,hey,_⟩ := hdf.2 e he
    have hxy : x = y := by
      apply (show functionOn x w from ⟨w,(hB x).mp hx⟩).ext ⟨w,(hB y).mp hy⟩
      intro i hi a
      obtain ⟨p,hp⟩ := pairCode_exists e i
      have h := (hcu.2 e he i hi p hp a).symm.trans (hdu.2 e he i hi p hp a)
      constructor
      · intro hxa
        obtain ⟨y',hey',hya⟩ := h.mp ⟨x,hex,hxa⟩
        exact hdf.single he hey' hey ▸ hya
      · intro hya
        obtain ⟨x',hex',hxa⟩ := h.mpr ⟨y,hey,hya⟩
        exact hcf.single he hex' hex ▸ hxa
    obtain rfl := hxy
    exact ⟨fun h => hcf.single he hex h ▸ hey,fun h => hdf.single he hey h ▸ hex⟩

theorem ground_color_tasks (hw : omegaSet w) (hW : powerSet W w) (hΩ : groundUltraEntries w Ω) :
    ∃ X, embeds X W ∧ ∀ c h f, groundColorTask Ω w c h f →
      ∃ p, belongs p X ∧ groundColorCode p c h f := by
  obtain ⟨B,hB,_⟩ := ground_functions w w
  obtain ⟨C,hC,_⟩ := ground_functions Ω B
  obtain ⟨D,hD,_⟩ := ground_product B B
  obtain ⟨X,hX,_⟩ := ground_product C D
  obtain ⟨Y,hY,_⟩ := ground_product W W
  have hYW := ground_powerset_square hw hW hY
  have hBW := hB.countable_code hw (embeds.refl w) (embeds.refl w) hW
  have hCW := groundFunctions.color_size hw hW (hΩ.countable hw) hB hC
  have hDW := (hD.embeds hY hBW hBW).trans hYW
  refine ⟨X,(hX.embeds hY hCW hDW).trans hYW,?_⟩
  rintro c h f ⟨hh,hc,hvec,hf⟩
  have hcb : belongs c C := (hC c).mpr
    (hc.bounded_by (fun e x h => (hB x).mpr (hvec e x h).1))
  obtain ⟨t,ht⟩ := pairCode_exists h f
  obtain ⟨p,hp⟩ := pairCode_exists c t
  exact ⟨p,(hX p).mpr ⟨c,hcb,t,(hD t).mpr ⟨h,(hB h).mpr hh,f,(hB f).mpr hf.1,ht⟩,hp⟩,t,hp,ht⟩

end Michael.Internal
