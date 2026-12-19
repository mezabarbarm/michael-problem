module

public import Michael.First.GroundLabelCoordinates

/-!
# Simultaneous domination of a countable family of Baire reals

The diagonal bound for a sequence of functions also dominates one
given function pointwise.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelDatum (L F m i a : M) : Prop :=
  ∃ b f, graphAt L i b ∧ graphAt F b f ∧ graphAt f m a

def groundLabelDatumF (L F m i a : Fin n) : Code n :=
  exQ (exQ (graphAtF L.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF
    F.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓ graphAtF (Fin.last (n+1))
    m.castSucc.castSucc a.castSucc.castSucc)))

theorem realize_groundLabelDatum (L F m i a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelDatumF L F m i a).Realize env vec ↔ groundLabelDatum (vec L) (vec F) (vec m) (vec
      i) (vec a) := by
  simp only [groundLabelDatumF, groundLabelDatum, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCeiling (w L F g m k : M) : Prop :=
  belongs k w ∧ (∀ a, graphAt g m a → belongs a k) ∧ ∀ i, belongs i m → ∀ a, groundLabelDatum L F
    m i a → belongs a k

def groundLabelCeilingF (w L F g m k : Fin n) : Code n :=
  belongsF k w ⊓ (allQ (impQ (graphAtF g.castSucc m.castSucc (Fin.last n)) (belongsF (Fin.last n)
    k.castSucc)) ⊓ allQ (impQ (belongsF (Fin.last n) m.castSucc) (allQ (impQ (groundLabelDatumF
    L.castSucc.castSucc F.castSucc.castSucc m.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1))) (belongsF (Fin.last (n+1)) k.castSucc.castSucc)))))

theorem realize_groundLabelCeiling (w L F g m k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCeilingF w L F g m k).Realize env vec ↔ groundLabelCeiling (vec w) (vec L) (vec F)
      (vec g) (vec m) (vec k) := by
  simp only [groundLabelCeilingF, groundLabelCeiling, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_graphAt,
    realize_groundLabelDatum, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X B L F g f m k h x b a r : M}

theorem groundLabelCeiling.exists (hw : omegaSet w) (hX : groundFunctions X w w)
    (hl : functionGraph L w B) (hf : functionGraph F B X) (hg : functionGraph g w w)
    (hm : belongs m w) : ∃ k, groundLabelCeiling w L F g m k := by
  obtain ⟨u,hu,he⟩ := ground_uniformize m (groundLabelDatumF 0 1 2 3 4) ![L,F,m] (by
    intro i hi
    obtain ⟨b,hb,hb',_⟩ := hl.2 i (hw.transitive m hm i hi)
    obtain ⟨f,hf0,hf',_⟩ := hf.2 b hb
    obtain ⟨a,_,ha,_⟩ := ((hX _).mp hf0).2 m hm
    simp only [realize_groundLabelDatum]
    exact ⟨a,b,f,hb',hf',ha⟩)
  simp only [realize_groundLabelDatum] at he
  have hu' : functionGraph u m w := hu.bounded_by (by
    intro i a ha
    obtain ⟨b,f,hb,hf',ha'⟩ := he _ _ ha
    have hb' := hl.value (hw.transitive _ hm _ (hu.domain ha)) hb
    exact ((hX f).mp (hf.value hb' hf')).value hm ha')
  obtain ⟨j,hj,hj'⟩ := hw.finite_values_bounded hm hu'
  obtain ⟨v,hv,hv',_⟩ := hg.2 m hm
  obtain ⟨k,hk,hjk,hvk⟩ := hw.bound_step hj hv
  refine ⟨k,hk,fun a ha => hg.single hm hv' ha ▸ hvk,?_⟩
  rintro i hi a ⟨b,f,hb,hf',ha⟩
  obtain ⟨a',ha',_⟩ := hu.entry hi
  obtain ⟨_,_,hb',hf'',ha''⟩ := he _ _ ha'
  obtain rfl := hl.single (hw.transitive _ hm _ hi) hb hb'
  have hb0 := hl.value (hw.transitive _ hm _ hi) hb
  obtain rfl := hf.single hb0 hf' hf''
  obtain rfl := ((hX _).mp (hf.value hb0 hf')).single hm ha ha''
  exact hjk _ (hj' _ _ hi ha')

theorem groundLabelEscapes.lower (hw : omegaSet w) (hf : functionGraph f w w)
    (ha : groundLabelEscapes x h w) (hr : belongs r w)
    (hle : ∀ m, belongs m w → isSubset r m → groundLabelBelow f m h m) :
    groundLabelEscapes x f w := by
  intro n hn
  obtain ⟨k,hk,hnk,hrk⟩ := hw.bound_step hn hr
  obtain ⟨m,hm,hkm,hbad⟩ := ha k hk
  have hrm : isSubset r m := fun u hu => hkm u ((hw.member_ordinal hk).1 r hrk u hu)
  refine ⟨m,hm,fun u hu => hkm _ (hnk _ hu),fun h => hbad ?_⟩
  intro u v hu hv a haz
  obtain ⟨c,_,hc,_⟩ := hf.2 m hm
  exact hle _ hm hrm c v hc hv a (h u c hu hc _ haz)

theorem ground_label_diagonal (hw : omegaSet w) (hX : groundFunctions X w w)
    (hB : embeds B w) (hb : belongs b B) (hf : functionGraph F B X) (hg : belongs g X) :
    ∃ h, belongs h X ∧ ∀ x, groundLabelEscapes x h w → groundLabelEscapes x g w ∧
      ∀ c f, graphAt F c f → groundLabelEscapes x f w := by
  obtain ⟨L,hL⟩ := hB.surjection hb
  obtain ⟨h,hh,he⟩ := ground_uniformize w (groundLabelCeilingF 0 1 2 3 4 5) ![w,L,F,g]
    (by
      intro m hm
      simp only [realize_groundLabelCeiling]
      exact groundLabelCeiling.exists hw hX hL.1 hf ((hX g).mp hg) hm)
  simp only [realize_groundLabelCeiling] at he
  have hh' : functionGraph h w w := hh.bounded_by fun _ _ h => (he _ _ h).1
  refine ⟨h,(hX h).mpr hh',fun x hx => ⟨?_,?_⟩⟩
  · obtain ⟨e,hew,_⟩ := hw.1.1
    apply hx.lower hw ((hX _).mp hg) hew
    intro m hm _ a k ha hk
    exact (hw.member_ordinal (hh'.value hm hk)).1 a ((he _ _ hk).2.1 a ha)
  · intro c f hcf
    have hc := functionOn.domain (f := F) (A := B) ⟨X,hf⟩ hcf
    obtain ⟨i,hi,hi'⟩ := hL.2 c hc
    obtain ⟨r,hr,hr'⟩ := hw.1.2 i hi
    apply hx.lower hw ((hX _).mp (hf.value hc hcf)) hr
    intro m hm hrm a k ha hk
    have him := hrm i ((hr' i).mpr (.inr rfl))
    exact (hw.member_ordinal (hh'.value hm hk)).1 a
      ((he _ _ hk).2.2 i him a ⟨c,f,hi',hcf,ha⟩)

end Michael.Internal
