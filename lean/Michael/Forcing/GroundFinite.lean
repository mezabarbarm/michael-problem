module

public import Michael.Forcing.GroundCountableUnion

/-!
# Finite sets and bounded finite sequences in the ground model

Finiteness is witnessed by an internal embedding into an element of the
ground model's ω. The induction below ranges over that same ω.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFinite (A w : M) : Prop := ∃ i, belongs i w ∧ embeds A i

def groundFiniteF (A w : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) w.castSucc ⊓ embedsF A.castSucc (Fin.last n))

theorem realize_groundFinite (A w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFiniteF A w).Realize e v ↔ groundFinite (v A) (v w) := by
  simp only [groundFiniteF,groundFinite,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_embeds,Fin.snoc_last,Fin.snoc_castSucc]

def groundValuesBound (f A k : M) : Prop :=
  ∀ x y, belongs x A → graphAt f x y → belongs y k

def groundValuesBoundF (f A k : Fin n) : Code n :=
  allQ (allQ (impQ
    (belongsF (Fin.last n).castSucc A.castSucc.castSucc ⊓
      graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (belongsF (Fin.last (n+1)) k.castSucc.castSucc)))

theorem realize_groundValuesBound (f A k : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundValuesBoundF f A k).Realize e v ↔ groundValuesBound (v f) (v A) (v k) := by
  simp only [groundValuesBoundF,groundValuesBound,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc,and_imp]

variable [M ⊨ ZFC.theory] {w i A B f a b : M}

theorem groundFinite.of_subset (h : groundFinite A w) (hB : isSubset B A) :
    groundFinite B w := by
  obtain ⟨i,hi,hAi⟩ := h
  exact ⟨i,hi,hAi.of_subset hB⟩

theorem groundFinite.omega_member (hi : belongs i w) : groundFinite i w :=
  ⟨i,hi,embeds.refl i⟩

theorem groundFinite.empty (hw : omegaSet w) (ha : isEmptySet A) : groundFinite A w := by
  obtain ⟨i,hi,he⟩ := hw.1.1
  exact ⟨i,hi,embeds.subset (fun x hx => (ha x hx).elim)⟩

theorem omegaSet.bound_step (hw : omegaSet w) (ha : belongs a w) (hb : belongs b w) :
    ∃ k, belongs k w ∧ isSubset a k ∧ belongs b k := by
  rcases ground_ordinal_compare (hw.member_ordinal ha) (hw.member_ordinal hb) with h | rfl | h
  · obtain ⟨k,hk,hbk⟩ := hw.1.2 b hb
    exact ⟨k,hk,(fun x hx => (hbk x).mpr (.inl ((hw.member_ordinal hb).1 a h x hx))),
      (hbk b).mpr (.inr rfl)⟩
  · obtain ⟨k,hk,hbk⟩ := hw.1.2 _ hb
    exact ⟨k,hk,(fun x hx => (hbk x).mpr (.inl hx)),(hbk _).mpr (.inr rfl)⟩
  · exact ⟨a,ha,fun _ h => h,h⟩

theorem omegaSet.finite_values_bounded (hw : omegaSet w) (hi : belongs i w)
    (hf : functionGraph f i w) : ∃ k, belongs k w ∧ groundValuesBound f i k := by
  let φ : Code 2 := allQ (impQ (functionGraphF 2 1 0)
    (exQ (belongsF 3 0 ⊓ groundValuesBoundF 2 1 3)))
  have h := ground_omega_induction hw φ ![w]
  simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionGraph,
    realize_belongs,realize_groundValuesBound] at h
  apply h _ _ i hi f hf
  · intro i he f hf
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k,hk,fun x _ hx _ => (he x hx).elim⟩
  · intro i hi ih s hs f hf
    have hiS : isSubset i s := fun x hx => (hs x).mpr (.inl hx)
    obtain ⟨g,hg,hgf⟩ := ground_graph_restrict f i w (fun x hx => by
      obtain ⟨y,hy,hxy,_⟩ := hf.2 x (hiS x hx)
      exact ⟨y,hy,hxy⟩) (fun x hx _ _ => hf.single (hiS x hx))
    obtain ⟨k,hk,hbound⟩ := ih g hg
    obtain ⟨a,ha,hia,_⟩ := hf.2 i ((hs i).mpr (.inr rfl))
    obtain ⟨k',hk',hkk',hak'⟩ := hw.bound_step hk ha
    refine ⟨k',hk',fun x y hx hxy => ?_⟩
    rcases (hs x).mp hx with hx | he
    · obtain ⟨z,_,hxz,_⟩ := hg.2 x hx
      have hxzf : graphAt f x z := by
        obtain ⟨p,hp,hpair⟩ := hxz
        exact ⟨p,hgf p hp,hpair⟩
      obtain rfl := hf.single (hiS x hx) hxzf hxy
      exact hkk' _ (hbound x _ hx hxz)
    · subst x
      exact (hf.single ((hs i).mpr (.inr rfl)) hia hxy) ▸ hak'

def groundFiniteSubsets (C A w : M) : Prop :=
  ∀ S, belongs S C ↔ isSubset S A ∧ groundFinite S w

def groundFiniteSubsetsF (C A w : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) C.castSucc)
    (isSubsetF (Fin.last n) A.castSucc ⊓ groundFiniteF (Fin.last n) w.castSucc))

omit [M ⊨ ZFC.theory] in
theorem realize_groundFiniteSubsets (C A w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFiniteSubsetsF C A w).Realize e v ↔ groundFiniteSubsets (v C) (v A) (v w) := by
  simp only [groundFiniteSubsetsF,groundFiniteSubsets,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_belongs,
    realize_isSubset,realize_groundFinite,Fin.snoc_last,Fin.snoc_castSucc]

theorem ground_finite_subsets (A w : M) : ∃! C, groundFiniteSubsets C A w := by
  obtain ⟨P,hP⟩ := ground_powerset A
  obtain ⟨C,hC⟩ := ground_separate P (groundFiniteF 1 0) ![w]
  have hc : groundFiniteSubsets C A w := by
    intro S
    simp only [hC,hP S,realize_groundFinite]
    rfl
  exact ⟨C,hc,fun D hd => extensionality fun S => (hd S).trans (hc S).symm⟩

end Michael.Internal
