module

public import Michael.Forcing.GroundRelativeLaverGeneric

/-!
# Localizing all rows at a single bounded cut

Select one countable family of deciding conditions predense in each row
below a master. If the family is supported on a prefix, projecting its
decisions gives a consistent and dense prefix table. Thinning that table
controls *every* decision of the original table below a lift.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R S L π s q p w B W U f : M}

theorem groundMasterSupply.predense_decisions (hm : groundMasterSupply S L w)
    (hl : preorderOn S L) (hs : belongs s S) (ht : groundDecisionTable L s w B W) :
    ∃ q U, graphAt L q s ∧ isSubset U S ∧ embeds U w ∧
      ∀ i, belongs i w → ∀ r, graphAt L r q → ∃ d y, belongs d U ∧
        groundDecision L s B W i d y ∧ groundCompatible L r d := by
  obtain ⟨E,F,hF,he⟩ := ground_function w (groundDecisionTestF 0 1 2 3 4 5 6)
    ![S,L,s,B,W] (by
      intro i _
      simp only [realize_groundDecisionTest]
      exact ground_decision_test S L s B W i)
  simp only [realize_groundDecisionTest] at he
  have hd : groundDenseFamily S L E := by
    intro D hD
    obtain ⟨i,hi,hid⟩ := hF.2 D hD
    exact ((he i hi D).mp hid).dense hl (ht i hi)
  obtain ⟨q,Y,hq,hy,hmaster⟩ := hm s hs E hF.reverse hd
  obtain ⟨U,hU,_⟩ := ground_intersection_set Y S
  refine ⟨q,U,hq,fun d hh => ((hU d).mp hh).2,hy.of_subset
    (fun d hh => ((hU d).mp hh).1),?_⟩
  intro i hi r hr
  obtain ⟨D,hD,hid,_⟩ := hF.1.2 i hi
  obtain ⟨d,hdy,hdd,u,hur,hud⟩ := hmaster D hD r hr
  have hc : groundCompatible L d s := ⟨u,hud,hl.2.2 _ _ _ hur (hl.2.2 _ _ _ hr hq)⟩
  obtain ⟨y,hy'⟩ := (((he i hi D).mp hid d).mp hdd).2.resolve_left (fun hn => hn hc)
  exact ⟨d,y,(hU d).mpr ⟨hdy,(hd D hD).1 d hdd⟩,hy',u,hur,hud⟩

theorem GroundProjection.localize_laver (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) (hr : preorderOn P R)
    (ht : groundDecisionTable L s w B W) (hf : groundFiniteRows L s w B W)
    (hq : graphAt L q s) (hqp : graphAt π q p)
    (hd : ∀ i, belongs i w → ∀ r, graphAt L r q → ∃ d y, belongs d U ∧
        groundDecision L s B W i d y ∧ groundCompatible L r d)
    (hsupp : ∀ r d a b, graphAt π r a → graphAt π d b → belongs d U →
      graphAt R a b → graphAt L r d)
    (hLav : groundLaver P R w) (hw : groundWidth w f) :
    ∃ u, graphAt L u s ∧ groundThinRows L u w B W f := by
  obtain ⟨Z,hZ⟩ := ground_union₂ w B
  let φ : Code 10 := exQ (exQ (belongsF 10 0 ⊓ (graphAtF 1 10 11 ⊓
    (graphAtF 2 7 11 ⊓ groundDecisionF 3 4 5 6 8 10 9))))
  obtain ⟨V,hV⟩ := ground_table P Z φ ![U,π,R,L,s,B,W]
  have he (a : M) (ha : belongs a P) (i : M) (hi : belongs i w) (y : M) (hy : belongs y B) :
      atomLookup V a i y ↔ ∃ d b, belongs d U ∧ graphAt π d b ∧ graphAt R a b ∧
        groundDecision L s B W i d y := by
    rw [hV a ha i ((hZ _).mpr (.inl hi)) y ((hZ _).mpr (.inr hy))]
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt,realize_groundDecision]
    rfl
  have hpred (i : M) (hi : belongs i w) (r a : M) (hra : graphAt π r a)
      (hrq : graphAt L r q) :
      ∃ c d y, graphAt R c a ∧ groundDecision R p B V i c y ∧
        groundDecision L s B W i d y ∧ groundCompatible L r d := by
    obtain ⟨d,y,hdu,hdy,u,hur,hud⟩ := hd i hi r hrq
    obtain ⟨b,_,hdb,_⟩ := hπ.graph.2 d (hl.2.1 _ _ hud).2
    obtain ⟨c,hc,huc,_⟩ := hπ.graph.2 u (hl.2.1 _ _ hur).1
    have hca := hπ.mono huc hra hur
    have hcp := hr.2.2 _ _ _ hca (hπ.mono hra hqp hrq)
    exact ⟨c,d,y,hca,⟨hcp,hdy.2.1,(he c hc i hi y hdy.2.1).mpr
      ⟨d,b,hdu,hdb,hπ.mono huc hdb hud,hdy⟩⟩,hdy,u,hur,hud⟩
  have ht' : groundDecisionTable R p w B V := by
    intro i hi
    constructor
    · rintro a y b z ⟨hap,hy,hya⟩ ⟨hbp,hz,hzb⟩ ⟨c,hca,hcb⟩
      obtain ⟨d,e,hdu,hde,hae,hd⟩ := (he a (hr.2.1 _ _ hap).1 i hi y hy).mp hya
      obtain ⟨u,l,huu,hul,hbl,hu⟩ := (he b (hr.2.1 _ _ hbp).1 i hi z hz).mp hzb
      obtain ⟨r,_,hrc⟩ := hπ.lift hqp (hr.2.2 _ _ _ hca hap)
      exact (ht i hi).1 _ _ _ _ hd hu
        ⟨r,hsupp r d c e hrc hde hdu (hr.2.2 _ _ _ hca hae),
          hsupp r u c l hrc hul huu (hr.2.2 _ _ _ hcb hbl)⟩
    · intro a hap
      obtain ⟨r,hrq,hra⟩ := hπ.lift hqp hap
      obtain ⟨c,_,y,hca,hcy,_⟩ := hpred i hi r a hra hrq
      exact ⟨c,y,hca,hcy⟩
  have hf' : groundFiniteRows R p w B V := by
    intro i hi E hE
    obtain ⟨D,hD,_⟩ := ground_possibilities L s B W i
    apply (hf i hi D hD).of_subset
    intro y hy
    obtain ⟨a,hap,hb,ha⟩ := (hE y).mp hy
    obtain ⟨d,_,_,_,_,hdy⟩ := (he a (hr.2.1 _ _ hap).1 i hi y hb).mp ha
    exact (hD y).mpr ⟨d,hdy⟩
  obtain ⟨a,hap,hn⟩ := hLav p (hπ.graph.value (hl.2.1 _ _ hq).1 hqp) B V ht' hf' f hw
  obtain ⟨u,huq,hua⟩ := hπ.lift hqp hap
  have hus := hl.2.2 _ _ _ huq hq
  refine ⟨u,hus,?_⟩
  intro i hi b hb E hE
  obtain ⟨D,hD,_⟩ := ground_possibilities R a B V i
  apply (hn i hi b hb D hD).of_subset
  intro y hy
  obtain ⟨r,hru,hyB,hry⟩ := (hE y).mp hy
  obtain ⟨k,_,hrk,_⟩ := hπ.graph.2 r (hl.2.1 _ _ hru).1
  obtain ⟨c,d,z,hck,hcz,hdz,hc⟩ := hpred i hi r k hrk (hl.2.2 _ _ _ hru huq)
  obtain rfl := (ht i hi).1 r y d z ⟨hl.2.2 _ _ _ hru hus,hyB,hry⟩ hdz hc
  exact (hD y).mpr ⟨c,hr.2.2 _ _ _ hck (hπ.mono hrk hua hru),hcz.2⟩

end Michael.Internal
