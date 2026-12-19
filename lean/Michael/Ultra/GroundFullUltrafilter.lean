module

public import Michael.Ultra.GroundFullFamily

/-!
# The selector and thinning requirements on one ultrafilter

The construction uses internal CH. The conditional presentation also
specifies the order in intermediate models where CH is not yet known.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w L A W K U c D E f v : M}

def groundUltraColors (Ω w U : M) : Prop :=
  ∀ c h f, groundColorTask Ω w c h f →
    ∃ D v, belongs D U ∧ groundColorVector w h v ∧ groundColorNarrow c D f v

def groundUltraColorsF (Ω w U : Fin n) : Code n :=
  let z := fun {m : ℕ} (i : Fin m) => i.castSucc.castSucc
  let l := fun i : Fin n => (z i).castSucc
  let c := (Fin.last n).castSucc.castSucc
  let h := (Fin.last (n+1)).castSucc
  let f := Fin.last (n+2)
  let D := (Fin.last (n+3)).castSucc
  let v := Fin.last (n+4)
  allQ (allQ (allQ (impQ (groundColorTaskF (l Ω) (l w) c h f)
    (exQ (exQ (belongsF D (z (l U)) ⊓ (groundColorVectorF (z (l w)) (z h) v ⊓
      groundColorNarrowF (z c) D (z f) v)))))))

theorem realize_groundUltraColors (Ω w U : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundUltraColorsF Ω w U).Realize e z ↔ groundUltraColors (z Ω) (z w) (z U) := by
  simp only [groundUltraColorsF,groundUltraColors,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_groundColorTask,realize_belongs,
    realize_groundColorVector,realize_groundColorNarrow,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraEnhanced (w Ω U : M) : Prop :=
  (∃ K W, groundHartogs w K ∧ powerSet W w ∧ embeds W K) →
    groundUltraSelectors Ω w U ∧ groundUltraColors Ω w U

def groundUltraEnhancedF (w Ω U : Fin n) : Code n :=
  let K := (Fin.last n).castSucc
  let W := Fin.last (n+1)
  impQ (exQ (exQ (groundHartogsF w.castSucc.castSucc K ⊓
    (powerSetF W w.castSucc.castSucc ⊓ embedsF W K))))
    (groundUltraSelectorsF Ω w U ⊓ groundUltraColorsF Ω w U)

theorem realize_groundUltraEnhanced (w Ω U : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundUltraEnhancedF w Ω U).Realize e z ↔ groundUltraEnhanced (z w) (z Ω) (z U) := by
  simp only [groundUltraEnhancedF,groundUltraEnhanced,exQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundHartogs,
    realize_powerSet,realize_embeds,realize_groundUltraSelectors,realize_groundUltraColors,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundColorNarrow.subset (hn : groundColorNarrow c D f v) (hs : isSubset E D) :
    groundColorNarrow c E f v := by
  intro i a b ha hb
  obtain ⟨X,hx,hb,hocc⟩ := hn i a b ha hb
  exact ⟨X,hx,hb,fun d ⟨e,he,h⟩ => hocc d ⟨e,hs e he,h⟩⟩

variable [M ⊨ ZFC.theory]

theorem groundRulesHeld.colors {o : M} (h : groundRulesHeld w A U)
    (hw : omegaSet w) (ho : isEmptySet o) (hmet : ∀ c h f, groundColorTask Ω w c h f →
      groundColorMet w c h f o A) : groundUltraColors Ω w U := by
  intro c a f ht
  obtain ⟨D,v,r,hv,hthin,hr,hra⟩ := hmet c a f ht
  obtain ⟨q,hq,_⟩ := ground_monotone_envelope hw ht.1
  obtain ⟨N,hn,_⟩ := hw.1.1
  obtain ⟨E,he,hacc⟩ := h r hra q hq N hn
  exact ⟨E,v,he,hv,hthin.subset (fun e h => (groundUltraAccept.cell hw ho hr).mp (hacc e h))⟩

/-- All internal functions, all uniformly finite selectors and all color
tasks use the same ultrafilter. -/
theorem ground_full_ultrafilter (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hl : groundUltraLengths w Ω L) (hK : groundHartogs w K) (hW : powerSet W w)
    (hk : embeds W K) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraDomination Ω w U ∧
      groundUltraSelectors Ω w U ∧ groundUltraColors Ω w U := by
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨T,X,A,ht,hX,hi,hs,hc⟩ := ground_full_family hw hΩ hK hW hk ho
  obtain ⟨U,hu,hL,hd,h⟩ := hi.ultrafilter hw hΩ hl
  exact ⟨U,hu,hL,hd,(h.selectors hw hΩ hu.1 ht hX hs).finite hw,h.colors hw ho hc⟩

theorem ground_enhanced_presentation (hw : omegaSet w) :
    ∃ Ω L U P R t, groundUltraEnhanced w Ω U ∧ groundUltraPresentation w Ω L U P R t := by
  by_cases h : ∃ K W, groundHartogs w K ∧ powerSet W w ∧ embeds W K
  · obtain ⟨K,W,hK,hW,hk⟩ := h
    obtain ⟨Ω,hΩ,_⟩ := ground_ultra_entries hw
    obtain ⟨L,hl,_⟩ := hΩ.lengths
    obtain ⟨U,hu,hU,hd,hs,hc⟩ := ground_full_ultrafilter hw hΩ hl hK hW hk
    obtain ⟨P,hp,_⟩ := ground_ultra_trees Ω L U hw
    obtain ⟨R,hr,_⟩ := ground_inclusion_order P
    obtain ⟨t,ht,_⟩ := ground_ultra_full Ω L hw
    exact ⟨Ω,L,U,P,R,t,fun _ => ⟨hs,hc⟩,hΩ,hl,hu,hU,hd,hp,hr,ht⟩
  obtain ⟨Ω,L,U,P,R,t,hp,_⟩ := ground_ultra_presentation hw
  exact ⟨Ω,L,U,P,R,t,fun h' => (h h').elim,hp⟩

end Michael.Internal
