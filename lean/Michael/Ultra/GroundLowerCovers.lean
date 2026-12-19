module

public import Michael.Ultra.GroundColorClip

/-!
# Subcovers of open lower covers of Baire space

The cover relation O has entries as its first coordinate. A prefix s
bounds precisely the reals whose first digits are at most those of s.
A good prefix admits a center vector and a thin subcover for every
growing budget. This file proves closure under the bar induction step.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w E O c h s v x m t f D : M}

def groundColorCovers (w O s D : M) : Prop :=
  ∀ x, functionGraph x w w → groundUltraAbove s x → ∃ e, belongs e D ∧ graphAt O e x

def groundColorCoversF (w O s D : Fin n) : Code n :=
  allQ (impQ (functionGraphF (Fin.last n) w.castSucc w.castSucc)
    (impQ (groundUltraAboveF s.castSucc (Fin.last n)) (exQ
      (belongsF (Fin.last (n+1)) D.castSucc.castSucc ⊓
        graphAtF O.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc))))

theorem realize_groundColorCovers (w O s D : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorCoversF w O s D).Realize e z ↔
      groundColorCovers (z w) (z O) (z s) (z D) := by
  simp only [groundColorCoversF,groundColorCovers,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_functionGraph,realize_groundUltraAbove,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundColorSolutions (w E O c s v : M) : Prop :=
  ∀ f, groundWidth w f → ∃ D, isSubset D E ∧ groundColorCovers w O s D ∧
    groundColorNarrow c D f v

def groundColorSolutionsF (w E O c s v : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  allQ (impQ (groundWidthF w.castSucc (Fin.last n))
    (exQ (isSubsetF (Fin.last (n+1)) (l E) ⊓
      (groundColorCoversF (l w) (l O) (l s) (Fin.last (n+1)) ⊓
       groundColorNarrowF (l c) (Fin.last (n+1)) (Fin.last n).castSucc (l v)))))

theorem realize_groundColorSolutions (w E O c s v : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorSolutionsF w E O c s v).Realize e z ↔
      groundColorSolutions (z w) (z E) (z O) (z c) (z s) (z v) := by
  simp only [groundColorSolutionsF,groundColorSolutions,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundWidth,realize_isSubset,realize_groundColorCovers,
    realize_groundColorNarrow,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorGood (w E O c h s : M) : Prop :=
  ∃ v, groundColorVector w h v ∧ groundColorSolutions w E O c s v

def groundColorGoodF (w E O c h s : Fin n) : Code n :=
  exQ (groundColorVectorF w.castSucc h.castSucc (Fin.last n) ⊓
    groundColorSolutionsF w.castSucc E.castSucc O.castSucc c.castSucc s.castSucc (Fin.last n))

theorem realize_groundColorGood (w E O c h s : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorGoodF w E O c h s).Realize e z ↔
      groundColorGood (z w) (z E) (z O) (z c) (z h) (z s) := by
  simp only [groundColorGoodF,groundColorGood,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundColorVector,realize_groundColorSolutions,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundUltraNext.above {a b : M} (ht : groundUltraNext w s b t)
    (hw : omegaSet w) (hs : functionGraph s m w) (hx : functionGraph x w w)
    (hsx : groundUltraAbove s x) (hma : graphAt x m a) (hab : belongs a b) :
    groundUltraAbove t x := by
  obtain ⟨i,j,hs',hj,ht,hst,hmb⟩ := ht
  obtain rfl := hs.domain_unique hs'
  intro k u d hku hkd
  have hk := (show functionOn t j from ⟨w,ht⟩).domain hkd
  rcases (hj k).mp hk with h|rfl
  · obtain ⟨p,_,hkp,_⟩ := hs.2 k h
    obtain rfl := ht.single hk hkd (hkp.mono hst)
    exact hsx k u d hku hkp
  · obtain rfl := hx.single ((show functionOn x w from ⟨w,hx⟩).domain hku) hku hma
    obtain rfl := ht.single hk hkd hmb
    exact (hw.member_ordinal (ht.value hk hkd)).1 _ hab

theorem groundColorGood.step (hw : omegaSet w) (hh : functionGraph h w w)
    (hm : belongs m w) (hs : functionGraph s m w)
    (hchild : ∀ n, belongs n w → ∃ t, groundUltraNext w s n t ∧ groundColorGood w E O c h t) :
    groundColorGood w E O c h s := by
  let φ : Code 8 := groundColorVectorF 0 1 7 ⊓ exQ
    (groundUltraNextF 0 2 6 8 ⊓ groundColorSolutionsF 0 3 4 5 8 7)
  obtain ⟨V,hV,hV'⟩ := ground_uniformize w φ ![w,h,s,E,O,c] (by
    intro n hn
    obtain ⟨t,ht,u,hu,hs⟩ := hchild n hn
    refine ⟨u,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundColorVector,realize_groundUltraNext,realize_groundColorSolutions]
    exact ⟨hu,t,ht,hs⟩)
  have child (n u : M) (hu : graphAt V n u) :
      groundColorVector w h u ∧ ∃ t, groundUltraNext w s n t ∧
        groundColorSolutions w E O c t u := by
    have h := hV' n u hu
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundColorVector,realize_groundUltraNext,realize_groundColorSolutions] at h
    exact h
  obtain ⟨v,hv,hl⟩ := ground_color_limit hw hh hV (fun n u h => (child n u h).1)
  refine ⟨v,hv,fun f hf => ?_⟩
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  let ψ : Code 9 := isSubsetF 8 1 ⊓ (groundColorBatchF 2 8 3 4 7 ⊓
    impQ (notQ (isEmptySetF 7)) (exQ (exQ (belongsF 7 9 ⊓
      (groundUltraNextF 0 5 9 10 ⊓ groundColorCoversF 0 6 10 8)))))
  obtain ⟨F,hF,hF'⟩ := ground_uniformize w ψ ![w,E,c,g,v,s,O] (by
    intro k hk
    simp only [ψ,exQ,impQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_isSubset,
      realize_groundColorBatch,realize_isEmptySet,realize_belongs,realize_groundUltraNext,
      realize_groundColorCovers]
    by_cases he : isEmptySet k
    · exact ⟨k,fun x hx => (he x hx).elim,groundColorBatch.empty he hg c v k,
        fun h => (h he).elim⟩
    obtain ⟨l,r,hl',hr,ht⟩ := hg.prepare_batch hw hk he
    obtain ⟨n,u,hkn,hu,hvu⟩ := hl l k hl' hk
    obtain ⟨hvec,t,hn,hsol⟩ := child n u hu
    obtain ⟨D,hD,hcov,hthin⟩ := hsol r hr
    exact ⟨D,hD,ht u v c D hvec.1 hvu hthin,fun _ => ⟨n,t,hkn,hn,hcov⟩⟩)
  have batch (k D : M) (hk : graphAt F k D) :
      isSubset D E ∧ groundColorBatch c D g v k ∧ (¬ isEmptySet k →
        ∃ n t, belongs k n ∧ groundUltraNext w s n t ∧ groundColorCovers w O t D) := by
    have h := hF' k D hk
    simp only [ψ,exQ,impQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_isSubset,
      realize_groundColorBatch,realize_isEmptySet,realize_belongs,realize_groundUltraNext,
      realize_groundColorCovers] at h
    exact h
  obtain ⟨D,hD⟩ := hF.union_range
  refine ⟨D,?_,?_,groundColorBatch.merge hw hf hg hsq hF
    (fun k A h => (batch k A h).2.1) (fun x => (hD x).mp)⟩
  · intro x hx
    obtain ⟨k,A,hk,hx⟩ := (hD x).mp hx
    exact (batch k A hk).1 x hx
  · intro x hx hsx
    obtain ⟨a,ha,hma,_⟩ := hx.2 m hm
    obtain ⟨k,hk,hak⟩ := hw.1.2 a ha
    have hak' := (hak a).mpr (.inr rfl)
    obtain ⟨A,hA,_⟩ := hF.entry hk
    obtain ⟨n,t,hkn,ht,hcov⟩ := (batch k A hA).2.2 (fun h => h a hak')
    have ht' := ht
    obtain ⟨i,j,hs',hj,hf,_,hn⟩ := ht
    have hnw := hf.value ((hj i).mpr (.inr rfl)) hn
    obtain ⟨e,he,ho⟩ := hcov x hx (ht'.above hw hs hx hsx hma
      ((hw.member_ordinal hnw).1 k hkn a hak'))
    exact ⟨e,(hD e).mpr ⟨k,A,hA,he⟩,ho⟩

theorem groundColorGood.leaf {e : M} (hc : functionOn c E)
    (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (he : belongs e E) (ho : ∀ x, functionGraph x w w → groundUltraAbove s x → graphAt O e x) :
    groundColorGood w E O c h s := by
  obtain ⟨v,hv,_⟩ := hc.entry he
  have hh := hvec e v hv
  obtain ⟨D,hD⟩ := doubleton_exists e e
  have hd := singleton_iff.mpr hD
  refine ⟨v,hh,fun f hf => ⟨D,fun x hx => ((hd x).mp hx).symm ▸ he,
    fun x hx hsx => ⟨e,(hd e).mpr rfl,ho x hx hsx⟩,?_⟩⟩
  intro i a b hia hib
  obtain ⟨X,hX⟩ := doubleton_exists b b
  have hx := singleton_iff.mpr hX
  refine ⟨X,hx.embed_nonempty (hf.2.1 i a hia),(hx b).mpr rfl,?_⟩
  rintro d ⟨e',he',x,hx',hid⟩
  obtain rfl := (hd e').mp he'
  obtain rfl := hc.single hv hx'
  exact (hx d).mpr (hh.1.single ((show functionOn v w from ⟨w,hh.1⟩).domain hib) hid hib)

/-- A lower cover open at every branch has thin subcovers for every width,
with one center chosen independently of the width. -/
theorem ground_open_lower_cover (hw : omegaSet w) (hh : functionGraph h w w)
    (hc : functionOn c E) (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (ho : ∀ x, functionGraph x w w → ∃ m, belongs m w ∧ ∃ s,
      groundRestriction s x m ∧ ∃ e, belongs e E ∧
      ∀ y, functionGraph y w w → groundUltraAbove s y → graphAt O e y) :
    ∃ v, groundColorVector w h v ∧ ∀ f, groundWidth w f →
      ∃ D, isSubset D E ∧ (∀ x, functionGraph x w w → ∃ e, belongs e D ∧ graphAt O e x) ∧
        groundColorNarrow c D f v := by
  obtain ⟨S,hS,_⟩ := ground_sequences w hw
  obtain ⟨B,hB⟩ := ground_separate S (groundColorGoodF 0 1 2 3 4 5) ![w,E,O,c,h]
  have hb (s : M) : belongs s B ↔ groundFiniteSequence s w w ∧ groundColorGood w E O c h s := by
    simp only [hB,hS s,realize_groundColorGood]
    rfl
  obtain ⟨o,_,he⟩ := hw.1.1
  have bar : belongs o B := by
    apply ground_bar_induction hw he
    · intro x hx
      obtain ⟨m,hm,s,hs,e,he,ht⟩ := ho x hx
      obtain ⟨t,ht',hr⟩ := hx.prefix (hw.transitive m hm)
      obtain rfl := hs.unique ⟨w,hx⟩ hr
      exact ⟨m,hm,s,hs,(hb s).mpr ⟨⟨m,hm,ht'⟩,groundColorGood.leaf hc hvec he ht⟩⟩
    · intro m hm s hs hchild
      refine (hb s).mpr ⟨⟨m,hm,hs⟩,groundColorGood.step hw hh hm hs ?_⟩
      intro n hn
      obtain ⟨t,ht,hb'⟩ := hchild n hn
      exact ⟨t,ht,((hb t).mp hb').2⟩
  obtain ⟨v,hv,hsol⟩ := ((hb o).mp bar).2
  refine ⟨v,hv,fun f hf => ?_⟩
  obtain ⟨D,hD,hcov,hthin⟩ := hsol f hf
  exact ⟨D,hD,fun x hx => hcov x hx (fun _ _ _ _ ⟨p,hp,_⟩ => (he p hp).elim),hthin⟩

end Michael.Internal
