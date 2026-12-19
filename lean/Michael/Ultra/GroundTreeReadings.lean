module

public import Michael.Ultra.GroundTreeStable

/-! # Coding the unavoidable values of all finite rows by a Baire vector -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w L P R T B W i y z s t H J h A V : M}

def groundTreeReading (w Ω U R T B W J h t v : M) : Prop :=
  groundColorVector w h v ∧ ∀ i a, graphAt v i a → ∃ y, graphAt J y a ∧
    groundTreeReach Ω U R T B W i y t

def groundTreeReadingF (w Ω U R T B W J h t v : Fin n) : Code n :=
  let z := fun x : Fin n => x.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let a := Fin.last (n+1)
  let y := Fin.last (n+2)
  groundColorVectorF w h v ⊓ allQ (allQ (impQ (graphAtF v.castSucc.castSucc i a)
    (exQ (graphAtF (z J) y a.castSucc ⊓
      groundTreeReachF (z Ω) (z U) (z R) (z T) (z B) (z W) i.castSucc y (z t)))))

theorem realize_groundTreeReading (w Ω U R T B W J h t v : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundTreeReadingF w Ω U R T B W J h t v).Realize e z ↔
      groundTreeReading (z w) (z Ω) (z U) (z R) (z T) (z B) (z W) (z J) (z h) (z t) (z v) := by
  simp only [groundTreeReadingF,groundTreeReading,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundColorVector,realize_graphAt,realize_groundTreeReach,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundFiniteRows.code (hf : groundFiniteRows R T w B W) (hw : omegaSet w) :
    ∃ A J h, injectiveGraph J A w ∧ functionGraph h w w ∧
      ∀ i, belongs i w → ∀ y, (∃ q, groundDecision R T B W i q y) →
        belongs y A ∧ ∀ a b, graphAt J y a → graphAt h i b → belongs a b := by
  obtain ⟨F,hF,hF'⟩ := ground_uniformize w (groundPossibilitiesF 0 1 2 3 4 5) ![R,T,B,W] (by
    intro i _
    simp only [realize_groundPossibilities]
    exact (ground_possibilities R T B W i).exists)
  simp only [realize_groundPossibilities] at hF'
  obtain ⟨A,hA⟩ := hF.union_range
  have haw : embeds A w := by
    apply hw.indexSize.union (embeds.refl w) hF
    · intro i hi D hid
      obtain ⟨m,hm,he⟩ := hf i hi D (hF' i D hid)
      exact he.weaken (hw.transitive m hm)
    · intro y hy
      obtain ⟨i,D,hid,h⟩ := (hA y).mp hy
      exact ⟨i,hF.domain hid,D,hid,h⟩
  obtain ⟨J,hJ⟩ := haw
  let φ : Code 5 := belongsF 4 0 ⊓ exQ (graphAtF 1 3 5 ⊓ groundValuesBoundF 2 5 4)
  obtain ⟨h,hh,hh'⟩ := ground_uniformize w φ ![w,F,J] (by
    intro i hi
    obtain ⟨D,hid,_⟩ := hF.entry hi
    obtain ⟨b,hb,hbd⟩ := groundFinite.values_bounded_on hw (hf i hi D (hF' i D hid)) hJ.1
      (fun x hx => (hA x).mpr ⟨i,D,hid,hx⟩)
    refine ⟨b,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt,realize_groundValuesBound]
    exact ⟨hb,D,hid,hbd⟩)
  have bounds (i b : M) (hb : graphAt h i b) : belongs b w ∧
      ∃ D, graphAt F i D ∧ groundValuesBound J D b := by
    have h := hh' i b hb
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt,realize_groundValuesBound] at h
    exact h
  refine ⟨A,J,h,hJ,hh.bounded_by (fun i b h => (bounds i b h).1),?_⟩
  intro i hi y hy
  obtain ⟨D,hid,_⟩ := hF.entry hi
  refine ⟨(hA y).mpr ⟨i,D,hid,(hF' i D hid y).mpr hy⟩,fun a b hya hib => ?_⟩
  obtain ⟨E,hie,he⟩ := (bounds i b hib).2
  exact he y a ((hF' i E hie y).mpr hy) hya

theorem groundUltraTree.readings (hT : groundUltraTree Ω w L U s T) (hw : omegaSet w)
    (hu : ultrafilterOn Ω U) (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionTable R T w B W) (hf : groundFiniteRows R T w B W) :
    ∃ A J h V, injectiveGraph J A w ∧ functionGraph h w w ∧ functionOn V T ∧
      ∀ t v, graphAt V t v → groundTreeReading w Ω U R T B W J h t v := by
  obtain ⟨A,J,h,hJ,hh,hcode⟩ := hf.code hw
  have ex (t : M) (ht : belongs t T) : ∃ v, groundTreeReading w Ω U R T B W J h t v := by
    let φ : Code 11 := exQ (graphAtF 0 11 10 ⊓
      (groundTreeReachF 1 2 3 4 5 6 9 11 7 ⊓ exQ (groundDecisionF 3 4 5 6 9 12 11)))
    obtain ⟨v,hv,hv'⟩ := ground_uniformize w φ ![J,Ω,U,R,T,B,W,t,h] (by
      intro i hi
      obtain ⟨D,hD,_⟩ := ground_possibilities R T B W i
      obtain ⟨y,hy,hreach⟩ := hT.reach hw hu hp hr (hd i hi) hD (hf i hi D hD) ht
      have hdec := (hD y).mp hy
      obtain ⟨a,_,hya,_⟩ := hJ.1.2 y (hcode i hi y hdec).1
      refine ⟨a,?_⟩
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundTreeReach,realize_groundDecision]
      exact ⟨y,hya,hreach,hdec⟩)
    have read (i a : M) (ha : graphAt v i a) :
        ∃ y, graphAt J y a ∧ groundTreeReach Ω U R T B W i y t ∧
          ∃ q, groundDecision R T B W i q y := by
      have h := hv' i a ha
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundTreeReach,realize_groundDecision] at h
      exact h
    refine ⟨v,⟨hv.bounded_by ?_,?_⟩,?_⟩
    · intro i a ha
      obtain ⟨y,hya,_,hy⟩ := read i a ha
      exact hJ.1.value (hcode i (hv.domain ha) y hy).1 hya
    · intro i a b ha hb
      obtain ⟨y,hya,_,hy⟩ := read i a ha
      exact (hcode i (hv.domain ha) y hy).2 a b hya hb
    · intro i a ha
      obtain ⟨y,hya,hy,_⟩ := read i a ha
      exact ⟨y,hya,hy⟩
  obtain ⟨V,hV,hV'⟩ := ground_uniformize T (groundTreeReadingF 0 1 2 3 4 5 6 7 8 9 10)
    ![w,Ω,U,R,T,B,W,J,h] (by
      intro t ht
      simp only [realize_groundTreeReading]
      exact ex t ht)
  simp only [realize_groundTreeReading] at hV'
  exact ⟨A,J,h,V,hJ,hh,hV,hV'⟩

theorem groundTreeReading.stable {v a : M} (h : groundTreeReading w Ω U R T B W J H t v)
    (hT : groundUltraTree Ω w L U s T) (ht : belongs t T) (hw : omegaSet w)
    (hu : ultrafilterOn Ω U) (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionTable R T w B W) (hJ : functionOn J A)
    (hv : functionOn V T) (hvec : ∀ t v, graphAt V t v → groundTreeReading w Ω U R T B W J H t v)
    (hia : graphAt v i a) :
    ∃ D, belongs D U ∧ ∀ e, belongs e D → ∃ u, groundUltraNext Ω t e u ∧
      groundSequenceDigit V u i a := by
  have hi := (show functionOn v w from ⟨w,h.1.1⟩).domain hia
  obtain ⟨y,hya,hy⟩ := h.2 i a hia
  obtain ⟨D,hD,hD'⟩ := hy.split hT ht hp hr hu
  refine ⟨D,hD,fun e he => ?_⟩
  obtain ⟨u,hn,hut,hy'⟩ := hD' e he
  obtain ⟨x,hx,_⟩ := hv.entry hut
  have hx' := hvec u x hx
  obtain ⟨b,_,hib,_⟩ := hx'.1.1.2 i hi
  obtain ⟨z,hzb,hz⟩ := hx'.2 i b hib
  obtain rfl := hy'.unique hz hT hut hw hu hp hr (hd i hi)
  obtain rfl := hJ.single hya hzb
  exact ⟨u,hn,x,hx,hib⟩

end Michael.Internal
