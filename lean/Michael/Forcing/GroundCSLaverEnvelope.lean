module

public import Michael.Forcing.GroundRelativeLaverTableMaster
public import Michael.Forcing.GroundRelativeLaverFusion
public import Michael.Forcing.GroundRealTrace

/-!
# One envelope chosen before the generic in countable-support Laver fusion

The countable hull need not consist of slaloms. Separate those slaloms
that have the designated width and adjoin the initial list D. Then one
old envelope H covers D everywhere and covers each of the hull's lists
eventually. For a raw name from A in the hull we only need the slalom
property in the actual extension; the tail threshold may depend on that
extension. No requirement that H itself be in the hull is imposed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w f g h d m U A S B E D p q P R t H : M}

theorem groundSlalom.hull_envelope (hw : omegaSet w) (hf : groundWidth w f)
    (hg : groundWidth w g)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hu : embeds U w) (hd : groundSlalom w g D) :
    ∃ H, groundSlalom w f H ∧
      (∀ i X Y, graphAt D i X → graphAt H i Y → isSubset X Y) ∧
      ∀ L, belongs L U → groundSlalom w g L →
        ∃ N, belongs N w ∧ groundSlalomTail w N L H := by
  obtain ⟨V,hV⟩ := ground_separate U (groundSlalomF 0 1 2) ![w,g]
  simp only [realize_groundSlalom] at hV
  change ∀ L, belongs L V ↔ belongs L U ∧ groundSlalom w g L at hV
  obtain ⟨D',hD'⟩ := doubleton_exists D D
  obtain ⟨T,hT⟩ := ground_union₂ V D'
  have he (x : M) : belongs x T ↔ belongs x V ∨ x = D :=
    (hT x).trans (or_congr_right (singleton_iff.mpr hD' x))
  have hVU : isSubset V U := fun _ e => ((hV _).mp e).1
  have ht : embeds T w := hw.indexSize.adjoin (embeds.of_subset hVU hu)
    (fun _ e => (he _).mp e)
  obtain ⟨H,hH,hD,h⟩ := groundSlalom.envelope hw hf hg hsq ht ((he D).mpr (.inr rfl)) (by
    intro L hL
    rcases (he L).mp hL with e|rfl
    · exact ((hV _).mp e).2
    · exact hd)
  exact ⟨H,hH,hD,fun L hl hl' => h L ((he L).mpr (.inl ((hV L).mpr ⟨hl,hl'⟩)))⟩

variable [Countable M]

theorem groundProper.laver_eventual_hull (hp : groundProper P R w) (hw : omegaSet w)
    (hl : groundLaver P R w) (ho : forcingOrder P R t)
    (hE : groundLabelAlphabet w B E) (hf : groundWidth w f)
    (hg : groundWidth w g) (hh : groundWidth w h)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hd : groundSlalom w g D) (A S : M) (hc : embeds S w) (hpP : belongs p P) :
    ∃ U q H, isSubset S U ∧ embeds U w ∧ belongs p U ∧ graphAt R q p ∧
      groundMasterOn P R U q ∧ groundSlalom w f H ∧
      (∀ i X Y, graphAt D i X → graphAt H i Y → isSubset X Y) ∧
      ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
        ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
          groundSlalom (hG.embed ho w) (hG.embed ho h) (hG.interpret ho.preorder Y) →
          ∃ N, belongs N w ∧ ∀ i, belongs i w → ¬ belongs i N → ∀ V Z K,
            graphAt E i V → graphAt (hG.interpret ho.preorder Y) (hG.embed ho i) Z →
            graphAt H i K → ∀ y, belongs y (hG.embed ho V) → belongs y Z →
              belongs y (hG.embed ho K) := by
  obtain ⟨U,q,hs,hu,hpU,hqp,hm,hcap⟩ :=
    hp.laver_normalized_hull hw hl ho hE hg hh hgh A S hc hpP
  obtain ⟨H,hH,hD,he⟩ := groundSlalom.hull_envelope hw hf hg hfg hu hd
  refine ⟨U,q,H,hs,hu,hpU,hqp,hm,hH,hD,?_⟩
  intro Y hyA hyU G hG hqG hy
  let _ := hG.zfc ho
  obtain ⟨L,hLu,hL,hcov⟩ := hcap Y hyA hyU G hG hqG hy
  obtain ⟨N,hN,ht⟩ := he L hLu hL
  refine ⟨N,hN,?_⟩
  intro i hi hiN V Z K hV hZ hK y hyv hyz
  obtain ⟨W,hW,_⟩ := hL.1.entry hi
  exact (hG.embed_subset ho W K).mpr (ht i hi hiN W K hW hK) y
    (hcov _ _ _ _ ((hG.embed_graph ho E i V).mpr hV) hZ
      ((hG.embed_graph ho L i W).mpr hW) y hyv hyz)

end Michael.Internal
