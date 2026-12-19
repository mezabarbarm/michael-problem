module

public import Michael.Ultra.GroundFinitePick

/-! # Simultaneous domination and all uniformly finite selector tests -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω U X S L K W : M}

def groundSelectorControl (w U X : M) : Prop :=
  ∃ f, groundMonPlus w f ∧ ∀ q, functionGraph q w w → ∀ N, belongs N w →
    ∃ D, belongs D U ∧ ∀ e, belongs e D → ∀ S, belongs S X → groundSelectorTest S f q N e

def groundSelectorControlF (w U X : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let f := Fin.last n
  let q := Fin.last (n+1)
  let N := Fin.last (n+2)
  let D := Fin.last (n+3)
  let e := Fin.last (n+4)
  let S := Fin.last (n+5)
  let test := allQ (impQ (belongsF e D.castSucc)
    (allQ (impQ (belongsF S (l X).castSucc.castSucc.castSucc.castSucc)
      (groundSelectorTestF S f.castSucc.castSucc.castSucc.castSucc.castSucc
        q.castSucc.castSucc.castSucc.castSucc N.castSucc.castSucc.castSucc e.castSucc))))
  exQ (groundMonPlusF w.castSucc f ⊓ allQ (impQ (functionGraphF q (l w) (l w))
    (allQ (impQ (belongsF N (l w).castSucc)
      (exQ (belongsF D (l U).castSucc.castSucc ⊓ test))))))

theorem realize_groundSelectorControl (w U X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSelectorControlF w U X).Realize a v ↔ groundSelectorControl (v w) (v U) (v X) := by
  simp only [groundSelectorControlF,groundSelectorControl,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundMonPlus,realize_functionGraph,
    realize_belongs,realize_groundSelectorTest,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraSelectors (Ω w U : M) : Prop :=
  ∀ S, groundFinitePick Ω w S → ∃ f, groundMonPlus w f ∧
    ∀ q, functionGraph q w w → ∀ N, belongs N w →
      ∃ D, belongs D U ∧ ∀ e, belongs e D → groundSelectorTest S f q N e

def groundUltraSelectorsF (Ω w U : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let S := Fin.last n
  let f := Fin.last (n+1)
  let q := Fin.last (n+2)
  let N := Fin.last (n+3)
  let D := Fin.last (n+4)
  let e := Fin.last (n+5)
  let test := allQ (impQ (belongsF e D.castSucc)
    (groundSelectorTestF S.castSucc.castSucc.castSucc.castSucc.castSucc
      f.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc N.castSucc.castSucc e))
  let holds := allQ (impQ (belongsF N (l w).castSucc.castSucc)
    (exQ (belongsF D (l U).castSucc.castSucc.castSucc ⊓ test)))
  allQ (impQ (groundFinitePickF Ω.castSucc w.castSucc S) (exQ (groundMonPlusF (l w) f ⊓
    allQ (impQ (functionGraphF q (l w).castSucc (l w).castSucc) holds))))

theorem realize_groundUltraSelectors (Ω w U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraSelectorsF Ω w U).Realize a v ↔ groundUltraSelectors (v Ω) (v w) (v U) := by
  simp only [groundUltraSelectorsF,groundUltraSelectors,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundMonPlus,realize_functionGraph,
    realize_belongs,realize_groundSelectorTest,realize_groundFinitePick,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundSelectorTest.raise {f b q N e : M} (h : groundSelectorTest S f q N e)
    (hf : functionGraph f w w) (hb : functionGraph b w w) (hle : groundUltraAbove b f) :
    groundSelectorTest S b q N e := by
  intro m D hp t ht hst
  obtain ⟨i,j,hni,hij,hjm,h⟩ := h m D hp t ht hst
  refine ⟨i,j,hni,hij,hjm,fun k a c hik hkj hka hkc => ?_⟩
  obtain ⟨d,_,hkd,_⟩ := hf.2 k ((show functionOn b w from ⟨w,hb⟩).domain hkc)
  exact fun z hz => hle k d c hkd hkc z (h k a d hik hkj hka hkd z hz)

theorem groundSingleSelectors.control (h : groundSingleSelectors Ω w U)
    (hw : omegaSet w) (hx : groundFinite X w) (hs : ∀ S, belongs S X → groundSinglePick S) :
    groundSelectorControl w U X := by
  let P := fun Y => isSubset Y X → groundSelectorControl w U Y
  refine ground_finite_induction hw (impQ (isSubsetF 3 2) (groundSelectorControlF 0 1 3))
    ![w,U,X] P ?_ ?_ ?_ hx (fun _ => id)
  · intro Y
    simp only [P,impQ,BoundedFormula.realize_imp,realize_isSubset,realize_groundSelectorControl]
    rfl
  · intro Y hy _
    obtain ⟨f,hf⟩ := hw.monPlus
    exact ⟨f,hf,fun _ _ _ _ => ⟨Ω,h.1.univ,fun _ _ S hS => (hy S hS).elim⟩⟩
  · intro Y _ ih S Z he hz
    obtain ⟨f,hf,hf'⟩ := ih (fun y hy => hz y ((he y).mpr (.inl hy)))
    obtain ⟨g,hg,hg'⟩ := h.2 S (hs S (hz S ((he S).mpr (.inr rfl))))
    obtain ⟨b,hb,hbf,hbg⟩ := ground_pair_envelope hw hf.1 hg.1
    refine ⟨b,hb,fun q hq N hn => ?_⟩
    obtain ⟨D,hd,hD⟩ := hf' q hq N hn
    obtain ⟨E,he',hE⟩ := hg' q hq N hn
    obtain ⟨F,hF,hI⟩ := h.1.intersection D E hd he'
    refine ⟨F,hF,fun e hfe T ht => ?_⟩
    rcases (he T).mp ht with h|rfl
    · exact (hD e ((hI e).mp hfe).1 T h).raise hf.1 hb.1 hbf
    · exact (hE e ((hI e).mp hfe).2).raise hg.1 hb.1 hbg

theorem groundSingleSelectors.finite (h : groundSingleSelectors Ω w U)
    (hw : omegaSet w) : groundUltraSelectors Ω w U := by
  intro S hs
  obtain ⟨X,hx,hX,hcover⟩ := hs.split
  have hu := h.1
  obtain ⟨f,hf,h⟩ := h.control hw hx hX
  refine ⟨f,hf,fun q hq N hn => ?_⟩
  obtain ⟨D,hD,hd⟩ := h q hq N hn
  refine ⟨D,hD,fun e he m Y hp t ht hst => ?_⟩
  obtain ⟨C,hc,hct⟩ := hcover e (hu.typed D hD e he) t hst
  exact hd e he C hc m Y hp t ht hct

theorem ground_selector_ultrafilter (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hl : groundUltraLengths w Ω L) (hK : groundHartogs w K) (hW : powerSet W w)
    (hk : embeds W K) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraDomination Ω w U ∧
      groundUltraSelectors Ω w U := by
  obtain ⟨U,hu,hL,hd,hs⟩ := ground_single_ultrafilter hw hΩ hl hK hW hk
  exact ⟨U,hu,hL,hd,hs.finite hw⟩

end Michael.Internal
