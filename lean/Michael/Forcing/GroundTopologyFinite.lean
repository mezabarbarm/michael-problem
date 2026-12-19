module

public import Michael.Forcing.GroundNoMichael

/-! # Intersections of finite families of internal open sets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundIntersection (W X A : M) : Prop :=
  ∀ x, belongs x W ↔ belongs x X ∧ ∀ U, belongs U A → belongs x U

def groundIntersectionF (W X A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) W.castSucc)
    (belongsF (Fin.last n) X.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc)
        (belongsF (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundIntersection (W X A : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundIntersectionF W X A).Realize e v ↔ groundIntersection (v W) (v X) (v A) := by
  simp only [groundIntersectionF,groundIntersection,allQ,iffQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

theorem functionGraph.restrict_range {f A B C : M} (hf : functionGraph f A B)
    (h : ∀ x y, graphAt f x y → belongs y C) : functionGraph f A C := by
  constructor
  · intro p hp
    obtain ⟨x,hx,y,_,hpair⟩ := hf.1 p hp
    exact ⟨x,hx,y,h x y ⟨p,hp,hpair⟩,hpair⟩
  · intro x hx
    obtain ⟨y,_,hy,hu⟩ := hf.2 x hx
    exact ⟨y,h x y hy,hy,hu⟩

variable [M ⊨ ZFC.theory] {w X T A : M}

theorem ground_finite_intersection (hw : omegaSet w) (hX : belongs X T)
    (hT : ∀ U, belongs U T → ∀ V, belongs V T →
      ∃ W, belongs W T ∧ intersectionSet W U V)
    (ha : groundFinite A w) (hAT : isSubset A T) :
    ∃ W, belongs W T ∧ groundIntersection W X A := by
  let φ : Code 3 := allQ (impQ (embedsF 3 2) (impQ (isSubsetF 3 1)
    (exQ (belongsF 4 1 ⊓ groundIntersectionF 4 0 3))))
  have h := ground_omega_induction hw φ ![X,T]
  simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_embeds,realize_isSubset,
    realize_belongs,realize_groundIntersection] at h
  obtain ⟨i,hi,hAi⟩ := ha
  apply h _ _ i hi A hAi hAT
  · intro i he A hemb hAT
    obtain ⟨f,hf,_⟩ := hemb
    have empty : isEmptySet A := by
      intro U hU
      obtain ⟨j,hj,_,_⟩ := hf.2 U hU
      exact he j hj
    exact ⟨X,hX,fun x => ⟨fun hx => ⟨hx,fun U hU => (empty U hU).elim⟩,And.left⟩⟩
  · intro i hi ih j hs A hemb hAT
    obtain ⟨f,hf,hfi⟩ := hemb
    have dom (U a : M) (h : graphAt f U a) : belongs U A :=
      functionOn.domain (f := f) (A := A) ⟨j,hf⟩ h
    by_cases hlast : ∃ U, graphAt f U i
    · obtain ⟨U,hUi⟩ := hlast
      have hUA := dom U i hUi
      obtain ⟨D,hD⟩ := ground_separate A (notQ (sameF 1 0)) ![U]
      have hd (V : M) : belongs V D ↔ belongs V A ∧ V ≠ U := by
        simp only [hD,notQ,BoundedFormula.realize_not,realize_same]
        rfl
      have hDi : embeds D i := by
        refine ground_injection D i (graphAtF 0 1 2) ![f] (graphAt f)
          (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_
          (fun V _ W _ a hV hW => hfi V W a ⟨hV,hW⟩)
        · intro V hV
          obtain ⟨a,_,ha,hu⟩ := hf.2 V ((hd V).mp hV).1
          exact ⟨a,ha,hu⟩
        · intro V hV a hVa
          rcases (hs a).mp (hf.value ((hd V).mp hV).1 hVa) with ha | he
          · exact ha
          · subst a
            exact (((hd V).mp hV).2 (hfi V U i ⟨hVa,hUi⟩)).elim
      obtain ⟨V,hVT,hV⟩ := ih D hDi (fun W hW => hAT W ((hd W).mp hW).1)
      obtain ⟨W,hWT,hW⟩ := hT V hVT U (hAT U hUA)
      refine ⟨W,hWT,fun x => ?_⟩
      change belongs x W ↔ belongs x X ∧ ∀ Z, belongs Z A → belongs x Z
      change groundIntersection V X D at hV
      rw [hW x,hV x]
      constructor
      · rintro ⟨⟨hx,hall⟩,hxU⟩
        refine ⟨hx,fun Z hZA => ?_⟩
        by_cases he : Z = U
        · exact he.symm ▸ hxU
        · exact hall Z ((hd Z).mpr ⟨hZA,he⟩)
      · rintro ⟨hx,hall⟩
        exact ⟨⟨hx,fun Z hZ => hall Z ((hd Z).mp hZ).1⟩,hall U hUA⟩
    · have hf' : functionGraph f A i := hf.restrict_range (fun U a hUa => by
        rcases (hs a).mp (hf.value (dom U a hUa) hUa) with ha | he
        · exact ha
        · subst a
          exact (hlast ⟨U,hUa⟩).elim)
      exact ih A ⟨f,hf',hfi⟩ hAT

theorem ground_topology_finite_intersection (hw : omegaSet w) (ht : topology X T)
    (ha : groundFinite A w) (hAT : isSubset A T) :
    ∃ W, belongs W T ∧ groundIntersection W X A :=
  ground_finite_intersection hw ht.1 ht.2.2.2.1 ha hAT

end Michael.Internal
