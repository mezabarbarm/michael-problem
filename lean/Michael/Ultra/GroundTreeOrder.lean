module

public import Michael.Ultra.GroundTrees
public import Michael.Forcing.GroundSmallCodes
public import Michael.Forcing.GroundDecision
public import Michael.Forcing.GroundInclusionOrder

/-!
# The internal order of increasing ultrafilter trees

An internal antichain injects into the set of finite stems since two
trees with the same stem have a common refinement. Thus a countable
entry alphabet gives the countable chain condition in M. Under the
index hypotheses the entire carrier also injects into K.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U L w P R t D K κ I C W : M}

def groundUltraTrees (Ω w L U P : M) : Prop :=
  ∀ T, belongs T P ↔ ∃ s, groundUltraTree Ω w L U s T

def groundUltraTreesF (Ω w L U P : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) P.castSucc)
    (exQ (groundUltraTreeF Ω.castSucc.castSucc w.castSucc.castSucc
      L.castSucc.castSucc U.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundUltraTrees (Ω w L U P : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraTreesF Ω w L U P).Realize a v ↔
      groundUltraTrees (v Ω) (v w) (v L) (v U) (v P) := by
  simp only [groundUltraTreesF,groundUltraTrees,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_iff,realize_belongs,realize_groundUltraTree,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraTrees.bound (h : groundUltraTrees Ω w L U P) (hd : groundSequences D Ω w)
    {E : M} (he : powerSet E D) : isSubset P E := by
  intro T ht
  obtain ⟨_,hT⟩ := (h T).mp ht
  exact (he T).mpr (hT.subset_sequences hd)

variable [M ⊨ ZFC.theory]

theorem ground_ultra_trees (Ω L U : M) (hw : omegaSet w) : ∃! P, groundUltraTrees Ω w L U P := by
  obtain ⟨D,hd,_⟩ := ground_sequences Ω hw
  obtain ⟨E,he⟩ := ground_powerset D
  obtain ⟨P,hp⟩ := ground_separate E (exQ (groundUltraTreeF 0 1 2 3 5 4)) ![Ω,w,L,U]
  simp only [exQ,BoundedFormula.realize_ex,realize_groundUltraTree] at hp
  have h : groundUltraTrees Ω w L U P := by
    intro T
    refine (hp T).trans ⟨And.right,fun ht => ⟨(he T).mpr ?_,ht⟩⟩
    obtain ⟨_,hT⟩ := ht
    exact hT.subset_sequences hd
  exact ⟨P,h,fun _ h' => extensionality fun T => (h' T).trans (h T).symm⟩

theorem groundUltraTrees.order (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (ht : groundUltraFull Ω w L t)
    (hw : omegaSet w) (hl : functionGraph L Ω w) (hu : groundLong Ω w L U) :
    forcingOrder P R t := by
  obtain ⟨s,_,hs⟩ := hw.1.1
  apply hr.forcing ((hp t).mpr ⟨s,ht.tree hw hl hu hs⟩)
  intro T hT
  obtain ⟨_,he⟩ := (hp T).mp hT
  exact he.le_full ht

theorem groundUltraTrees.chain (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (hu : ultrafilterOn Ω U)
    (hw : omegaSet w) (hΩ : embeds Ω w) : groundChainBound P R w := by
  obtain ⟨E,he,_⟩ := ground_sequences Ω hw
  intro D hd
  refine embeds.trans ?_ (he.countable hw hΩ)
  refine ground_injection D E (groundUltraTreeF 0 1 2 3 5 4) ![Ω,w,L,U]
    (fun T s => groundUltraTree Ω w L U s T)
    (fun _ _ => realize_groundUltraTree _ _ _ _ _ _ _ _) ?_ ?_ ?_
  · intro T ht
    obtain ⟨s,hs⟩ := (hp T).mp (hd.1 T ht)
    exact ⟨s,hs,fun _ h => h.stem_unique hs⟩
  · intro T _ s hs
    exact hs.subset_sequences he s hs.1
  · intro S hs T ht s hS hT
    apply hd.2 S hs T ht
    obtain ⟨G,hg,hg'⟩ := hS.intersection hT hu
    have hG := (hp G).mpr ⟨s,hg⟩
    exact ⟨G,(hr.at_iff G S).mpr ⟨hG,hd.1 S hs,fun x hx => ((hg' x).mp hx).1⟩,
      (hr.at_iff G T).mpr ⟨hG,hd.1 T ht,fun x hx => ((hg' x).mp hx).2⟩⟩

theorem groundIndexSystem.ultraTrees_small (h : groundIndexSystem w W K κ I C)
    (hp : groundUltraTrees Ω w L U P) (hΩ : embeds Ω w) : embeds P K := by
  obtain ⟨E,he,_⟩ := ground_sequences Ω h.omega
  obtain ⟨D,hd⟩ := ground_powerset E
  exact embeds.of_subset (hp.bound he hd) (h.sequence_subsets_small hΩ he hd)

theorem groundIndexSystem.ultraTreeOrder (h : groundIndexSystem w W K κ I C)
    (hΩ : embeds Ω w) (hl : functionGraph L Ω w)
    (hun : ∀ i, belongs i w → ∃ e, belongs e Ω ∧ ∃ m, graphAt L e m ∧ belongs i m) :
    ∃ U P R t, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraTrees Ω w L U P ∧
      groundInclusionOrder P R ∧ groundUltraFull Ω w L t ∧ forcingOrder P R t ∧
      embeds P K ∧ groundChainBound P R w := by
  obtain ⟨U,hu,hU⟩ := ground_long_ultrafilter h.omega hl hun
  obtain ⟨P,hp,_⟩ := ground_ultra_trees Ω L U h.omega
  obtain ⟨R,hr,_⟩ := ground_inclusion_order P
  obtain ⟨t,ht,_⟩ := ground_ultra_full Ω L h.omega
  exact ⟨U,P,R,t,hu,hU,hp,hr,ht,hp.order hr ht h.omega hl hU,h.ultraTrees_small hp hΩ,
    hp.chain hr hu.1 h.omega hΩ⟩

end Michael.Internal
