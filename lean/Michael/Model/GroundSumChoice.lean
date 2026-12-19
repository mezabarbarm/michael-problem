module

public import Michael.Model.GroundSum

/-!
# The size test in an intermediate model

When the internal power set of the naturals embeds in K the order
is the specified lottery. At a hypothetical stage failing that test
one uses a singleton. The distinction is made inside the forcing
language and can be eliminated once preservation is proved.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w W K Q Z m : M}

def separativeOnF (P R : Fin n) : Code n :=
  let x := Fin.last n
  let y := Fin.last (n+1)
  let z := Fin.last (n+2)
  let r := Fin.last (n+3)
  let l := fun k : Fin n => k.castSucc.castSucc
  allQ (allQ (impQ (belongsF x.castSucc (l P)) (impQ (belongsF y (l P))
    (impQ (notQ (graphAtF (l R) x.castSucc y)) (exQ (belongsF z (l P).castSucc ⊓
      (graphAtF (l R).castSucc z x.castSucc.castSucc ⊓
        allQ (impQ (belongsF r (l P).castSucc.castSucc)
          (impQ (graphAtF (l R).castSucc.castSucc r z.castSucc)
            (notQ (graphAtF (l R).castSucc.castSucc r y.castSucc.castSucc)))))))))))

theorem realize_separativeOn (P R : Fin n) (e : Empty → M) (v : Fin n → M) :
    (separativeOnF P R).Realize e v ↔ separativeOn (v P) (v R) := by
  simp only [separativeOnF,separativeOn,allQ,exQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundSumChoice (K Q Z m : M) : Prop :=
  ∃ w W, omegaSet w ∧ powerSet W w ∧
    ((embeds W K ∧ groundSum w Q Z m) ∨ (¬embeds W K ∧ singletonSet Q m))

def groundSumChoiceF (K Q Z m : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let w := (Fin.last n).castSucc
  let W := Fin.last (n+1)
  exQ (exQ (omegaSetF w ⊓ (powerSetF W w ⊓
    ((embedsF W (l K) ⊓ groundSumF w (l Q) (l Z) (l m)) ⊔
      (notQ (embedsF W (l K)) ⊓ singletonSetF (l Q) (l m))))))

def groundProposedF : Code 4 :=
  forcingOrderF 1 2 3 ⊓ (embedsF 1 0 ⊓ (separativeOnF 1 2 ⊓ groundSumChoiceF 0 1 2 3))

def groundSumChoiceSentence : language.Sentence :=
  allQ (impQ (exQ (belongsF 1 0)) groundProposedF.ex.ex.ex)

variable [M ⊨ ZFC.theory]

theorem realize_groundSumChoice (K Q Z m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSumChoiceF K Q Z m).Realize e v ↔ groundSumChoice (v K) (v Q) (v Z) (v m) := by
  simp only [groundSumChoiceF,groundSumChoice,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_omegaSet,realize_powerSet,realize_embeds,realize_groundSum,realize_singletonSet,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundSumChoice.actual (h : groundSumChoice K Q Z m) (hw : omegaSet w)
    (hW : powerSet W w) (hk : embeds W K) : groundSum w Q Z m := by
  obtain ⟨v,V,hv,hV,h⟩ := h
  obtain rfl : v = w := extensionality fun a => ⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩
  obtain rfl : V = W := extensionality fun a => (hV a).trans (hW a).symm
  exact (h.resolve_right (fun hn => hn.1 hk)).2

theorem ground_sum_choice (hK : ∃ a, belongs a K) :
    ∃ Q Z m, forcingOrder Q Z m ∧ embeds Q K ∧ separativeOn Q Z ∧ groundSumChoice K Q Z m := by
  obtain ⟨w,hw⟩ := ground_omega M
  obtain ⟨W,hW⟩ := ground_powerset w
  by_cases hk : embeds W K
  · obtain ⟨Q,Z,m,h⟩ := ground_sum hw
    exact ⟨Q,Z,m,h.order,(h.small hw hW).trans hk,h.separative hw,w,W,hw,hW,.inl ⟨hk,h⟩⟩
  obtain ⟨m,hm⟩ := hK
  obtain ⟨Q,hq⟩ := doubleton_exists m m
  have hQ := singleton_iff.mpr hq
  obtain ⟨Z,hz,_⟩ := ground_inclusion_order Q
  have ho := hz.order ((hQ m).mpr rfl) (by
    intro x hx
    obtain rfl := (hQ x).mp hx
    exact fun _ => id)
  refine ⟨Q,Z,m,ho,embeds.subset (fun x hx => ((hQ x).mp hx).symm ▸ hm),?_,
    w,W,hw,hW,.inr ⟨hk,hQ⟩⟩
  intro x y hx hy hn
  obtain rfl := (hQ y).mp hy
  exact (hn (ho.2.2.2.2 x hx)).elim

theorem ground_sum_choice_sentence (M : Type u) [language.Structure M] [M ⊨ ZFC.theory] :
    M ⊨ groundSumChoiceSentence := by
  change (BoundedFormula.Realize groundSumChoiceSentence (default : Empty → M) default)
  simp only [groundSumChoiceSentence,groundProposedF,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_forcingOrder,realize_embeds,realize_separativeOn,realize_groundSumChoice]
  intro K hK
  exact ground_sum_choice (K := K) hK

end Michael.Internal
