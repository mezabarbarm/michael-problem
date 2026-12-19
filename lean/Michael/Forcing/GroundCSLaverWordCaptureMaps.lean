module

public import Michael.Forcing.GroundCSLaverClosure
public import Michael.Forcing.GroundRelativeLaverPredensityScopes

/-!
# Reading labels formed from arbitrary pairs of diagram vertices

The closure uses the actual maps of the diagram, which need not be
ground objects of an earlier extension. The alphabet at (n,l) is the
product of the full order and the carrier at l.
-/


@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {A D : M}

theorem groundClosedSets.word_capture_maps [Countable M] (hw : omegaSet w)
    (hA : functionOn A w) (hD : functionOn D w) (hT : functionOn T w) (S Y : M) :
    ∃ Y', isSubset Y Y' ∧ ∀ X, transitiveSet X → isSubset Y' X → groundClosedSets w X
      (fun U => ∀ n l P R c Q X', belongs n w → belongs l w → belongs n U → belongs l U →
        graphAt A n P → graphAt D n R → graphAt T n c → graphAt A l Q →
        groundProduct X' S Q → forcingOrder P R c →
        ∀ z, belongs z U → groundWordCaptureAt P R c w X' z U) := by
  obtain ⟨I,hI,_⟩ := hA.range
  obtain ⟨V,hV⟩ := ground_union I
  have hsub (i P : M) (hi : graphAt A i P) : isSubset P V :=
    fun x hx => (hV x).mpr ⟨P,(hI P).mpr ⟨i,hi⟩,hx⟩
  obtain ⟨H,hH⟩ := ground_powerset V
  obtain ⟨K,hK,_⟩ := ground_product S V
  obtain ⟨L,hL⟩ := ground_powerset K
  obtain ⟨Z₁,hZ₁⟩ := pairCode_exists H L
  obtain ⟨Z₂,hZ₂⟩ := pairCode_exists A D
  obtain ⟨Z₃,hZ₃⟩ := pairCode_exists T Y
  obtain ⟨Z₄,hZ₄⟩ := pairCode_exists Z₁ Z₂
  obtain ⟨Z,hZ⟩ := pairCode_exists Z₄ Z₃
  obtain ⟨Y',hZY,hY'⟩ := ground_transitive_bound Z
  have hY := (hY'.pair_entries (hY'.pair_entries hZY hZ).2 hZ₃).2
  refine ⟨Y',hY' _ hY,?_⟩
  intro X hX hYX'
  obtain ⟨h₄,h₃⟩ := hX.pair_entries (hYX' _ hZY) hZ
  obtain ⟨h₁,h₂⟩ := hX.pair_entries h₄ hZ₄
  obtain ⟨hHX,hLX⟩ := hX.pair_entries h₁ hZ₁
  obtain ⟨hAX,hDX⟩ := hX.pair_entries h₂ hZ₂
  obtain ⟨hTX,_⟩ := hX.pair_entries h₃ hZ₃
  have hprod := groundClosedSets.binary hw X (groundProductF 3 0 1) ![S]
    (fun Q _ J => groundProduct J S Q)
    (fun _ _ _ => realize_groundProduct _ _ _ _ _)
    (fun Q _ _ _ h h' => (ground_product S Q).unique h h')
  apply ((groundClosedSets.word_scopes hw X).and hw (hprod.and hw
    ((groundClosedSets.cs_lookup hw hX hAX hDX hA hD).and hw
      (groundClosedSets.constant hw hTX)))).imp
  rintro U hUX _ ⟨hc,hpr,⟨he,hh⟩,ht⟩ n l P R c Q X' _ _ hnu hlu hp hr hct hq hx ho
  obtain ⟨hpU,hrU⟩ := hh n hnu P R hp hr
  have hcU := he.1 T n c (ht n hnu) hnu hct w hT
  obtain ⟨Z',hz',_⟩ := hD.entry (hA.domain hq)
  have hqU := (hh l hlu Q Z' hq hz').1
  have hxX := hX L hLX X' ((hL X').mpr (by
    intro z hz
    obtain ⟨a,ha,b,hb,hp⟩ := (hx z).mp hz
    exact (hK z).mpr ⟨a,ha,b,hsub _ _ hq _ hb,hp⟩))
  have hxU := hpr Q hqU Q hqU X' hxX hx
  have hpar : groundParameters P R X :=
    ⟨hX _ (hUX P hpU),fun J hJ => hX H hHX J
      ((hH J).mpr (fun _ e => hsub _ _ hp _ (hJ.1 _ e)))⟩
  exact hc P hpU R hrU c hcU X' hxU hpar (hX _ hxX) ho

end Michael.Internal
