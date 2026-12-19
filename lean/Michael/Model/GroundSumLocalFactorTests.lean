module

public import Michael.Model.GroundSumLocalProper
public import Michael.Model.GroundSumLocalRestore

/-! # Preparing all dense tests before selecting the pair of hulls -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}
variable {C V κ X₀ Y₀ m I D₀ W γ i j δ : M}

def groundLayerFactorTests (V C w γ P R i E : M) : Prop :=
  isSubset γ i → ∀ S L π, groundLayer V C w i S L → groundHistoryProjection π S P γ →
    groundFactorTests R S L π E

def groundLayerFactorTestsF {n : ℕ} (V C w γ P R i E : Fin n) : Code n :=
  groundReindex (impQ (isSubsetF 3 6) (allQ (allQ (allQ
    (impQ (groundLayerF 0 1 2 6 8 9) (impQ (groundHistoryProjectionF 10 8 4 3)
      (groundFactorTestsF 5 8 9 10 7))))))) ![V,C,w,γ,P,R,i,E]

omit [M ⊨ ZFC.theory] in
theorem realize_groundLayerFactorTests {n : ℕ} (V C w γ P R i E : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundLayerFactorTestsF V C w γ P R i E).Realize e v ↔
      groundLayerFactorTests (v V) (v C) (v w) (v γ) (v P) (v R) (v i) (v E) := by
  simp only [groundLayerFactorTestsF,groundLayerFactorTests,realize_groundReindex,impQ,allQ,
    BoundedFormula.realize_imp,BoundedFormula.realize_all,realize_isSubset,realize_groundLayer,
    realize_groundHistoryProjection,realize_groundFactorTests]
  rfl

variable {H : M}

theorem groundSumIteration.layer_tests
    (h : groundSumIteration w D₀ κ C V X₀ Y₀ m) (hs : groundIndexSystem w W D₀ κ I C)
    (hγl : groundLayer V C w γ P R)
    (ha : groundHistoryParameters κ C w D H A) :
    groundClosedSets w A (fun E => ∀ i, belongs i D → belongs i E →
      groundLayerFactorTests V C w γ P R i E) := by
  have hκ := hs.second.cardinal.1
  apply groundClosedSets.indexed hs.omega D A (groundLayerFactorTestsF 0 1 2 3 4 5 6 7)
    ![V,C,w,γ,P,R] (groundLayerFactorTests V C w γ P R)
    (fun _ _ => realize_groundLayerFactorTests _ _ _ _ _ _ _ _ _ _)
  intro i hid
  by_cases hγi : isSubset γ i
  · obtain ⟨S,L,t,hS,hL,_,hl⟩ :=
      h.1.order hs.alphabet (ha.bound hκ hid) ((ha.cuts.ordinal hκ).member hid).1
    obtain ⟨π,hπ,hu⟩ := ground_history_projection hS hγl.1 hγi
    have hst := ha.stage hid hS
    apply (groundClosedSets.factor_tests hs.omega R π hl.preorder
      (A := A) (fun _ e => ha.point _ (hst _ e)) (fun _ e => ha.sets _ (fun _ z => hst _ (e _ z)))).imp
    intro E _ _ h' _ S' L' π' hs' hπ'
    obtain ⟨rfl,rfl⟩ := (show groundLayer V C w i S L from ⟨hS,hL⟩).unique hs'
    obtain rfl := hu π' hπ'
    exact h'
  · exact (groundClosedSets.constant hs.omega (ha.cut _ hid)).imp
      (fun _ _ _ _ h' => (hγi h').elim)

/-- A master at the first cut can be required below an arbitrary
prescribed active label from the new hull. The cut need not be γ. -/
theorem groundLocalMasterSystem.factor_initial [Countable M]
    (hm : groundLocalMasterSystem V C w κ D₀ E)
    (hγl : groundLayer V C w γ P R) (hi : groundLayer V C w i S L)
    (hγ : ordinalSet γ) (hio : ordinalSet i) (hγi : isSubset γ i) (hiκ : isSubset i κ)
    (hγe : belongs γ E) (hie : belongs i E)
    (hπ : groundHistoryProjection π S P γ) (f : GroundFactor hg ho π S L Q Z)
    (h : groundFactorHull hg ho S E Q Z U) (ht : groundFactorTests R S L π E)
    (hr : ∃ r ∈ G, groundMasterOn P R E r)
    (hx : belongs X Q) (hxu : belongs X U) :
    ∃ t, groundMasterOn Q Z U t ∧ graphAt Z t X := by
  obtain ⟨x,d,hxd,hd,rfl⟩ := (f.carrier _).mp hx
  obtain ⟨r,hr,hrm⟩ := hr
  obtain ⟨p,hp,hpr,hpd⟩ := hg.directed hr hd
  have hmp : groundMasterOn P R E p :=
    fun D hde hD q hqp => hrm D hde hD q (ho.2.2.1 _ _ _ hqp hpr)
  have hxs := (show functionOn π S from ⟨P,hπ.1⟩).domain hxd
  have hxe := (h.points x hxs).mpr hxu
  obtain ⟨F,hF⟩ := groundLocalRequest.relation P S (graphAtF 0 3 1 ⊓ sameF 4 2) ![R,d,x]
  simp only [BoundedFormula.realize_inf,realize_graphAt,realize_same] at hF
  change ∀ a y, graphAt F a y ↔ belongs a P ∧ belongs y S ∧ graphAt R a d ∧ y = x at hF
  obtain ⟨s,hsp,hms,hit⟩ := hm.tagged_all hio hiκ hie γ hγ hγi hγe P R hγl S L hi π hπ
    p (hg.domain hp) hmp F (by
      constructor
      · intro a y hay
        obtain ⟨_,_,had,rfl⟩ := (hF _ _).mp hay
        exact ⟨hxe,hxs,d,hxd,had⟩
      · intro a hap
        have ha := (ho.2.1 _ _ hap).1
        exact ⟨a,x,ho.1 a ha,(hF _ _).mpr ⟨ha,hxs,ho.2.2.1 _ _ _ hap hpd,rfl⟩⟩)
  have hsS := (show functionOn π S from ⟨P,hπ.1⟩).domain hsp
  refine ⟨_,h.new_master f ht hms,f.up (f.active.mpr ⟨p,hp,hsp⟩) ?_⟩
  by_contra hn
  obtain ⟨u,_,hus,hno⟩ := hm.separative i hio hiκ S L hi s x hsS hxs hn
  obtain ⟨z,a,b,y,hzu,_,_,hby,hzy⟩ := hit u hus
  obtain rfl := ((hF _ _).mp hby).2.2.2
  exact hno z (f.order.2.1 _ _ hzu).1 hzu hzy

end Michael.Internal
