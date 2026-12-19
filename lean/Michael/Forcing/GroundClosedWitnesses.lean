module

public import Michael.Forcing.GroundClosedProjection

/-! # Closing countable parameter sets under choices of witnesses -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {n : ℕ}
variable {w A B P R : M}

theorem groundClosedSets.choose (hw : omegaSet w) (A : M)
    (φ : Code (n+3)) (v : Fin n → M) (r : M → M → M → Prop)
    (hr : ∀ x y z, groundStep φ v x y z ↔ r x y z) :
    groundClosedSets w A (fun U => ∀ x, belongs x U → ∀ y, belongs y U →
      (∃ z, belongs z A ∧ r x y z) → ∃ z, belongs z U ∧ r x y z) := by
  obtain ⟨R,hR⟩ := ground_wellOrder A
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let b' := fun k : Fin n => (b k).castSucc
  let a := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let f := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc.castSucc
  let y := (Fin.last (n+3)).castSucc
  let z := Fin.last (n+4)
  let t := Fin.last (n+5)
  let ψ := belongsF z a ⊓
    (groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b x) y) z) ⊓
      notQ (exQ (graphAtF f t z.castSucc ⊓
        groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b' x.castSucc) y.castSucc) t))))
  let v' : Fin (n+2) → M := Fin.snoc (Fin.snoc v A) R
  let s := fun x y z => belongs z A ∧ r x y z ∧ ¬∃ t, graphAt R t z ∧ r x y t
  have eq (u d e : M) : groundStep ψ v' u d e ↔ s u d e := by
    have hb : Fin.snoc (Fin.snoc (Fin.snoc v' u) d) e ∘ b = v := by
      funext k
      simp only [b,v',Function.comp_apply,Fin.snoc_castSucc]
    have hb' (j : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v' u) d) e) j ∘ b' = v := by
      funext k
      simp only [b',b,v',Function.comp_apply,Fin.snoc_castSucc]
    simp only [groundStep,ψ,a,f,x,y,z,t,notQ,exQ,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,BoundedFormula.realize_ex,realize_belongs,
      realize_graphAt,realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,Fin.snoc_castSucc,hb,hb']
    simp only [v',Fin.snoc_last,Fin.snoc_castSucc,s]
    exact and_congr_right fun _ => and_congr (hr _ _ _) (not_congr
      (exists_congr fun i => and_congr_right fun _ => hr _ _ _))
  have hc := groundClosedSets.binary hw A ψ v' s eq (by
    rintro u d e e' ⟨he,hre,hne⟩ ⟨he',hre',hne'⟩
    rcases hR.total he he' with h|h|h
    · exact h
    · exact (hne' ⟨e,h,hre⟩).elim
    · exact (hne ⟨e',h,hre'⟩).elim)
  apply hc.imp
  rintro U _ _ h x hx y hy ⟨z,hz,hrz⟩
  obtain ⟨D,hD⟩ := ground_separate A φ (Fin.snoc (Fin.snoc v x) y)
  have hd (u : M) : belongs u D ↔ belongs u A ∧ r x y u :=
    (hD u).trans (and_congr_right fun _ => hr _ _ _)
  obtain ⟨e,he,hm⟩ := hR.2.2.2 D (fun _ h => ((hd _).mp h).1) ⟨z,(hd z).mpr ⟨hz,hrz⟩⟩
  obtain ⟨hea,hre⟩ := (hd e).mp he
  refine ⟨e,h x hx y hy e hea ⟨hea,hre,?_⟩,hre⟩
  rintro ⟨i,hie,hri⟩
  have hne : i ≠ e := by
    rintro rfl
    exact hR.2.1 _ hie
  exact hR.2.1 _ (hR.2.2.1 _ _ _ hie (hm i ((hd i).mpr ⟨(hR.1 _ _ hie).1,hri⟩) hne))

theorem groundClosedSets.select_member (hw : omegaSet w) (A : M) :
    groundClosedSets w A (fun U => ∀ X, belongs X U →
      (∃ x, belongs x A ∧ belongs x X) → ∃ x, belongs x U ∧ belongs x X) := by
  have h := groundClosedSets.choose hw A (belongsF 2 0) (default : Fin 0 → M)
    (fun X _ x => belongs x X) (fun _ _ _ => realize_belongs _ _ _ _)
  exact h.imp (fun _ _ _ g X hx => g X hx X hx)

theorem groundClosedSets.select_graph (hw : omegaSet w) (A f : M) :
    groundClosedSets w A (fun U => ∀ D, belongs D U → ∀ y, belongs y U →
      (∃ x, belongs x A ∧ belongs x D ∧ graphAt f x y) →
        ∃ x, belongs x U ∧ belongs x D ∧ graphAt f x y) :=
  groundClosedSets.choose hw A (belongsF 3 1 ⊓ graphAtF 0 3 2) ![f]
    (fun D y x => belongs x D ∧ graphAt f x y) (by
      intro _ _ _
      simp only [groundStep,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
      rfl)

theorem groundClosedSets.images (hw : omegaSet w) (A f : M) :
    groundClosedSets w A (fun U => ∀ D, belongs D U →
      ∀ Y, belongs Y A → groundGraphImage f D Y → belongs Y U) := by
  have h := groundClosedSets.binary hw A (groundGraphImageF 0 1 3) ![f]
    (fun D _ Y => groundGraphImage f D Y) (fun _ _ _ => realize_groundGraphImage _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun x => (e x).trans (e' x).symm)
  exact h.imp fun _ _ _ g D hd => g D hd D hd

end Michael.Internal
