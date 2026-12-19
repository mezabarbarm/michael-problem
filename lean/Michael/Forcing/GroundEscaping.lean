module

public import Michael.Forcing.GroundSmallCodes
public import Michael.Forcing.GroundTopologyFinite
public import Michael.Forcing.GroundUniformize
public import Michael.Forcing.GroundClosureAbove
public import Michael.Forcing.GroundHistories

/-! # Internal CH and a family escaping every pointwise bound

All choices are first-order choices *inside* the model. An injection of
Baire space into the first uncountable ordinal suffices. At index a, inject
the predecessors of a into omega and beat each earlier real at the distinct
coordinate assigned to it. No well-foundedness in the ambient universe
is needed. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D : M}

def groundEscaping (F K B w : M) : Prop :=
  functionGraph F K B ∧
  ∀ f, belongs f B → ∃ b, belongs b K ∧
    ∀ a, belongs a K → belongs b a → ∀ g, graphAt F a g →
      ∃ n, belongs n w ∧ ∃ m u, graphAt f n m ∧ graphAt g n u ∧ belongs m u

private theorem diagonal (hw : omegaSet w) (hB : baireSpace B w)
    (he : injectiveGraph e B K) (ha : embeds a w) :
    ∃ g, belongs g B ∧ ∀ f k, graphAt e f k → belongs k a →
      ∃ n, belongs n w ∧ ∃ m u, graphAt f n m ∧ graphAt g n u ∧ belongs m u := by
  obtain ⟨t,ht⟩ := ha
  let φ : Code 5 := belongsF 4 0 ⊓ allQ (allQ (allQ (impQ
    (graphAtF 1 5 6 ⊓ (graphAtF 2 6 3 ⊓ graphAtF 5 3 7)) (belongsF 7 4))))
  have hφ (n u : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,e,t] n) u) ↔
      belongs u w ∧ ∀ f k m, graphAt e f k ∧ graphAt t k n ∧ graphAt f n m → belongs m u := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  have hdom : functionOn e B := ⟨K,he.1⟩
  obtain ⟨g,⟨Y,hy⟩,hg⟩ := ground_uniformize w φ ![w,e,t] (by
    intro n hn
    simp only [hφ]
    by_cases h : ∃ f k, graphAt e f k ∧ graphAt t k n
    · obtain ⟨f,k,hfk,hkn⟩ := h
      have hf := (hB f).mp (hdom.domain hfk)
      obtain ⟨m,hm,hfm,hu⟩ := hf.2 n hn
      obtain ⟨u,huw,hus⟩ := hw.1.2 m hm
      refine ⟨u,huw,?_⟩
      rintro f' k' m' ⟨hf'k',hk'n,hf'm'⟩
      obtain rfl := ht.2 k k' n ⟨hkn,hk'n⟩
      obtain rfl := he.2 f f' k ⟨hfk,hf'k'⟩
      obtain rfl := hu m' hf'm'
      exact (hus _).mpr (.inr rfl)
    · obtain ⟨z,hz,_⟩ := hw.1.1
      exact ⟨z,hz,fun f k _ h' => (h ⟨f,k,h'.1,h'.2.1⟩).elim⟩)
  simp only [hφ] at hg
  refine ⟨g,(hB g).mpr (hy.restrict_range fun i j hij => (hg i j hij).1),?_⟩
  intro f k hfk hka
  obtain ⟨n,hn,hkn,_⟩ := ht.1.2 k hka
  obtain ⟨m,_,hfm,_⟩ := ((hB f).mp (hdom.domain hfk)).2 n hn
  obtain ⟨u,_,hgu,_⟩ := hy.2 n hn
  exact ⟨n,hn,m,u,hfm,hgu,(hg n u hgu).2 f k m ⟨hfk,hkn,hfm⟩⟩

theorem ground_escaping (hw : omegaSet w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hBK : embeds B K) :
    ∃ F, groundEscaping F K B w := by
  obtain ⟨e,he⟩ := hBK
  let φ : Code 5 := belongsF 4 0 ⊓ allQ (allQ (impQ (graphAtF 1 5 6 ⊓ belongsF 6 3)
    (exQ (belongsF 7 2 ⊓ exQ (exQ (graphAtF 5 7 8 ⊓ (graphAtF 4 7 9 ⊓ belongsF 8 9)))))))
  have hφ (a g : M) : φ.Realize default (Fin.snoc (Fin.snoc ![B,e,w] a) g) ↔
      belongs g B ∧ ∀ f k, graphAt e f k ∧ belongs k a →
        ∃ n, belongs n w ∧ ∃ m u, graphAt f n m ∧ graphAt g n u ∧ belongs m u := by
    simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨F,⟨Y,hy⟩,hF⟩ := ground_uniformize K φ ![B,e,w] (by
    intro a ha
    obtain ⟨g,hg,hd⟩ := diagonal hw hB he (hK.small a ha)
    exact ⟨g,(hφ _ _).mpr ⟨hg,fun f k h => hd f k h.1 h.2⟩⟩)
  simp only [hφ] at hF
  refine ⟨F,hy.restrict_range (fun a g hag => (hF a g hag).1),?_⟩
  intro f hf
  obtain ⟨b,hb,hfb,_⟩ := he.1.2 f hf
  exact ⟨b,hb,fun a _ hba g hag => (hF a g hag).2 f b ⟨hfb,hba⟩⟩

end Michael.Internal
