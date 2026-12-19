module

public import Michael.Forcing.GroundCompactClosed

/-! # Eventual domination of the ground model's real functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLeFrom (f g N w : M) : Prop :=
  ∀ i, belongs i w → ¬belongs i N → ∀ a b,
    graphAt f i a → graphAt g i b → isSubset a b

def groundLeFromF (f g N w : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc
  let b := Fin.last (n+2)
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (impQ (notQ (belongsF (Fin.last n) N.castSucc))
      (allQ (allQ (impQ (graphAtF (l f) i a)
        (impQ (graphAtF (l g) i b) (isSubsetF a b)))))))

theorem realize_groundLeFrom (f g N w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLeFromF f g N w).Realize e v ↔ groundLeFrom (v f) (v g) (v N) (v w) := by
  simp only [groundLeFromF,groundLeFrom,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    realize_belongs,realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundEventuallyLE (f g w : M) : Prop :=
  ∃ N, belongs N w ∧ groundLeFrom f g N w

def groundEventuallyLEF (f g w : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) w.castSucc ⊓
    groundLeFromF f.castSucc g.castSucc (Fin.last n) w.castSucc)

theorem realize_groundEventuallyLE (f g w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundEventuallyLEF f g w).Realize e v ↔ groundEventuallyLE (v f) (v g) (v w) := by
  simp only [groundEventuallyLEF,groundEventuallyLE,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_groundLeFrom,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w f g h N K a b c : M}

theorem ordinalSet.subset_iff_le (ha : ordinalSet a) (hb : ordinalSet b) :
    isSubset a b ↔ belongs a b ∨ a = b := by
  constructor
  · intro hab
    rcases ground_ordinal_compare ha hb with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (ground_not_self b (hab b h)).elim
  · rintro (h|rfl)
    · exact fun x hx => hb.1 a h x hx
    · exact fun _ hx => hx

theorem ordinalSet.subset_mem (ha : ordinalSet a) (hb : ordinalSet b)
    (hc : ordinalSet c) (hab : isSubset a b) (hbc : belongs b c) : belongs a c := by
  rcases (ha.subset_iff_le hb).mp hab with h | rfl
  · exact hc.1 b hbc a h
  · exact hbc

omit [M ⊨ ZFC.theory] in
theorem groundLeFrom.restrict (h : groundLeFrom f g N w) (hNK : isSubset N K) :
    groundLeFrom f g K w :=
  fun i hi hin a b hfa hgb => h i hi (fun e => hin (hNK i e)) a b hfa hgb

theorem groundEventuallyLE.refl (hw : omegaSet w) (hf : functionGraph f w w) :
    groundEventuallyLE f f w := by
  obtain ⟨N,hN,_⟩ := hw.1.1
  refine ⟨N,hN,fun i hi _ a b hfa hfb => ?_⟩
  obtain rfl := hf.single hi hfa hfb
  exact fun _ hx => hx

theorem groundEventuallyLE.trans (hw : omegaSet w) (hg : functionGraph g w w)
    (hfg : groundEventuallyLE f g w) (hgh : groundEventuallyLE g h w) :
    groundEventuallyLE f h w := by
  obtain ⟨N,hN,hfg⟩ := hfg
  obtain ⟨L,hL,hgh⟩ := hgh
  obtain ⟨K,hK,hNK,hLK⟩ := hw.bound_step hN hL
  have hLsub : isSubset L K := (hw.member_ordinal hK).1 L hLK
  refine ⟨K,hK,fun i hi hin a c hfa hhc => ?_⟩
  obtain ⟨b,_,hgb,_⟩ := hg.2 i hi
  exact fun x hx => (hgh.restrict hLsub i hi hin b c hgb hhc) x
    ((hfg.restrict hNK i hi hin a b hfa hgb) x hx)

end Michael.Internal
