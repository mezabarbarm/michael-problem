module

public import Michael.Ultra.GroundColorTasks

/-!
# One invariant family meeting both kinds of tasks

Each stage first adjoins one selector rule and then one color cell.
Both lists are indexed by the same internal first uncountable ordinal.
The final family need not be internally countable.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w H A C o E K W : M}

def groundColorMet (w c h f o A : M) : Prop :=
  ∃ D v r, groundColorVector w h v ∧ groundColorNarrow c D f v ∧ pairCode r D o ∧ belongs r A

def groundColorMetF (w c h f o A : Fin n) : Code n :=
  let z := fun i : Fin n => i.castSucc.castSucc.castSucc
  let D := (Fin.last n).castSucc.castSucc
  let v := (Fin.last (n+1)).castSucc
  let r := Fin.last (n+2)
  exQ (exQ (exQ (groundColorVectorF (z w) (z h) v ⊓ (groundColorNarrowF (z c) D (z f) v ⊓
    (pairCodeF r D (z o) ⊓ belongsF r (z A))))))

theorem realize_groundColorMet (w c h f o A : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorMetF w c h f o A).Realize e z ↔
      groundColorMet (z w) (z c) (z h) (z f) (z o) (z A) := by
  simp only [groundColorMetF,groundColorMet,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundColorVector,realize_groundColorNarrow,
    realize_pairCode,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorGoal (Ω w E o i A : M) : Prop :=
  ∀ p c h f, graphAt E p i → groundColorCode p c h f → groundColorTask Ω w c h f →
    groundColorMet w c h f o A

def groundFullGoalF : Code 7 :=
  allQ (impQ (graphAtF 2 7 5) (impQ (groundSinglePickF 7)
    (exQ (exQ (groundMonPlusF 1 8 ⊓ (pairCodeF 9 7 8 ⊓ belongsF 9 6)))))) ⊓
  allQ (allQ (allQ (allQ (impQ (graphAtF 3 7 5) (impQ (groundColorCodeF 7 8 9 10)
    (impQ (groundColorTaskF 0 1 8 9 10) (groundColorMetF 1 8 9 10 4 6)))))))

theorem realize_groundFullGoal (Ω w I E o i A : M) :
    groundUltraGoal groundFullGoalF ![Ω,w,I,E,o] i A ↔
      groundSelectorGoal w I i A ∧ groundColorGoal Ω w E o i A := by
  simp only [groundUltraGoal,groundFullGoalF,groundSelectorGoal,groundColorGoal,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundSinglePick,realize_groundMonPlus,
    realize_pairCode,realize_belongs,realize_groundColorCode,realize_groundColorTask,
    realize_groundColorMet]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_color_step {X : M} (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ho : isEmptySet o) (he : injectiveGraph E X K)
    (hh : ∀ D, isSubset D Ω → ∀ r, pairCode r D o → belongs r H)
    (ha : groundUltraGood Ω w H A C) (hc : embeds C w) (i : M) :
    ∃ B, isSubset C B ∧ groundUltraGood Ω w H A B ∧ embeds B w ∧ groundColorGoal Ω w E o i B := by
  by_cases h : ∃ p c h f, graphAt E p i ∧ groundColorCode p c h f ∧ groundColorTask Ω w c h f
  · obtain ⟨p,c,h,f,hp,hcode,hf,hc',hvec,hwidth⟩ := h
    obtain ⟨B,D,v,r,hd,hv,hthin,hr,hB,hcw,hi⟩ :=
      ha.2.2.slim hw hΩ hc hf hc' hvec hwidth ho
    have hsub : isSubset C B := fun x hx => (hB x).mpr (.inl hx)
    refine ⟨B,hsub,⟨fun x hx => hsub x (ha.1 x hx),?_,hi⟩,hcw,?_⟩
    · intro x hx
      rcases (hB x).mp hx with hx|rfl
      · exact ha.2.1 x hx
      · exact hh D hd _ hr
    · intro p' c' h' f' hp' hcode' _
      obtain rfl := he.2 _ _ _ ⟨hp,hp'⟩
      obtain ⟨rfl,rfl,rfl⟩ := hcode.unique hcode'
      exact ⟨D,v,r,hv,hthin,hr,(hB _).mpr (.inr rfl)⟩
  exact ⟨C,fun _ => id,ha,hc,
    fun p c h' f hp hcode ht => (h ⟨p,c,h',f,hp,hcode,ht⟩).elim⟩

theorem ground_full_family (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hK : groundHartogs w K) (hW : powerSet W w) (hk : embeds W K) (ho : isEmptySet o) :
    ∃ T X A, groundSequences T w w ∧ groundProduct X Ω T ∧ groundUltraInvariant Ω w A ∧
      (∀ S, isSubset S X → groundSinglePick S →
        ∃ f r, groundMonPlus w f ∧ pairCode r S f ∧ belongs r A) ∧
      ∀ c h f, groundColorTask Ω w c h f → groundColorMet w c h f o A := by
  obtain ⟨T,ht,_⟩ := ground_sequences w hw
  obtain ⟨X,hX,_⟩ := ground_product Ω T
  have hx := hX.countable_of_countable hw (hΩ.countable hw) (ht.countable hw (embeds.refl w))
  obtain ⟨Y,hy⟩ := ground_powerset X
  obtain ⟨I,hI⟩ := (hx.powersets hy hW).trans hk
  obtain ⟨B,hB,_⟩ := ground_functions w w
  obtain ⟨J,hJ⟩ := ground_pair_bound Y B
  obtain ⟨V,hV,hcodes⟩ := ground_color_tasks hw hW hΩ
  obtain ⟨E,hE⟩ := hV.trans hk
  obtain ⟨Q,hQ⟩ := ground_powerset Ω
  obtain ⟨O,hO⟩ := doubleton_exists o o
  obtain ⟨L,hL⟩ := ground_pair_bound Q O
  obtain ⟨H,hH⟩ := ground_union₂ J L
  have good : groundUltraGood Ω w H o o :=
    ⟨fun _ => id,fun x h => (ho x h).elim,.empty hw hΩ ho⟩
  obtain ⟨A,ha,_,hall⟩ := ground_ultra_recursion hw hΩ good
    (embeds.subset (fun x h => (ho x h).elim)) hK.cardinal.1 hK.small
    groundFullGoalF ![Ω,w,I,E,o] (by
      intro i _ C hC hc
      simp only [realize_groundFullGoal]
      obtain ⟨D,hcd,hd,hdw,hsel⟩ := ground_selector_step hw hΩ hI
        (fun S hS f r hf hr => (hH r).mpr (.inl (hJ S hS f ((hB f).mpr hf.1) r hr))) hC hc i
      obtain ⟨F,hdf,hf,hfw,hcolor⟩ := ground_color_step hw hΩ ho hE
        (fun D hD r hr => (hH r).mpr (.inr
          (hL D ((hQ D).mpr hD) o ((hO o).mpr (.inr rfl)) r hr))) hd hdw i
      refine ⟨F,fun x hx => hdf x (hcd x hx),hf,hfw,?_,hcolor⟩
      intro S hi hs
      obtain ⟨f,r,hf,hr,hr'⟩ := hsel S hi hs
      exact ⟨f,r,hf,hr,hdf r hr'⟩)
  refine ⟨T,X,A,ht,hX,ha.2.2,?_,?_⟩
  · intro S hs hsingle
    obtain ⟨i,hi,hsi,_⟩ := hI.1.2 S ((hy S).mpr hs)
    obtain ⟨C,hc,h⟩ := hall i hi
    obtain ⟨f,r,hf,hr,hc'⟩ := ((realize_groundFullGoal _ _ _ _ _ _ _).mp h).1 S hsi hsingle
    exact ⟨f,r,hf,hr,hc r hc'⟩
  · intro c h f ht
    obtain ⟨p,hp,hcode⟩ := hcodes c h f ht
    obtain ⟨i,hi,hpi,_⟩ := hE.1.2 p hp
    obtain ⟨C,hc,h⟩ := hall i hi
    obtain ⟨D,v,r,hv,hthin,hr,hc'⟩ :=
      ((realize_groundFullGoal _ _ _ _ _ _ _).mp h).2 p c _ f hpi hcode ht
    exact ⟨D,v,r,hv,hthin,hr,hc r hc'⟩

end Michael.Internal
