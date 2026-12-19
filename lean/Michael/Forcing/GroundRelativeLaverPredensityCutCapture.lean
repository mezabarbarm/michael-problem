module

public import Michael.Forcing.GroundRelativeLaverPredensityScopes

/-!
# One closure requirement for label pairs at all cuts

This uses the same history parameters as the simultaneous master
construction.  The order at i and the product S × Q at j enter the hull
by uniqueness of their definitions, rather than by assuming closure
under all subsets of either order.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {D κ C V T A₀ : M}

def groundWordCutCapture (T C w D S U : M) : Prop :=
  ∀ i, belongs i D → belongs i U → ∀ j, belongs j D → belongs j U →
    ∀ P R, groundLayer T C w i P R → ∀ Q, groundHistories Q j C w →
      ∀ c, groundBlank c i → forcingOrder P R c → ∀ X, groundProduct X S Q →
        ∀ f, belongs f U → groundWordCaptureAt P R c w X f U

theorem groundClosedSets.word_cut_capture [Countable M] (hw : omegaSet w)
    (hist : groundHistoryParameters κ C w D V A₀) (hA : transitiveSet A)
    (hsub : isSubset A₀ A) (hS : isSubset S V) (T : M) :
    groundClosedSets w A (groundWordCutCapture T C w D S) := by
  have hstage := groundClosedSets.binary hw A (groundHistoriesF 4 2 0 1) ![C,w]
    (fun i _ P => groundHistories P i C w)
    (fun _ _ _ => realize_groundHistories _ _ _ _ _ _)
    (fun _ _ _ _ h h' => extensionality fun x => (h x).trans (h' x).symm)
  have horder := groundClosedSets.binary hw A (groundHistoryOrderF 3 2 0 1) ![T]
    (fun i P R => groundHistoryOrder R P T i)
    (fun _ _ _ => realize_groundHistoryOrder _ _ _ _ _ _)
    (fun _ _ _ _ h h' => extensionality fun x => (h x).trans (h' x).symm)
  have htop := groundClosedSets.binary hw A (groundBlankF 2 0) (default : Fin 0 → M)
    (fun i _ c => groundBlank c i)
    (fun _ _ _ => realize_groundBlank _ _ _ _)
    (fun i _ _ _ h h' => (ground_blank i).unique h h')
  have hprod := groundClosedSets.binary hw A (groundProductF 3 0 1) ![S]
    (fun Q _ X => groundProduct X S Q)
    (fun _ _ _ => realize_groundProduct _ _ _ _ _)
    (fun Q _ _ _ h h' => (ground_product S Q).unique h h')
  apply ((groundClosedSets.word_scopes hw A).and hw
    (hstage.and hw (horder.and hw (htop.and hw hprod)))).imp
  rintro U _ _ ⟨hc,hs,hr,ht,hx⟩ i hi hiu j hj hju P R hp Q hq c hci ho X hX
  have hPV := hist.stage hi hp.1
  have hQV := hist.stage hj hq
  have hPU := hs i hiu i hiu P (hsub P (hist.sets P hPV)) hp.1
  have hQU := hs j hju j hju Q (hsub Q (hist.sets Q hQV)) hq
  have hRA := hsub R (hist.relations R (by
    intro z hz
    obtain ⟨x,hx,y,hy,_,hp⟩ := (hp.2 z).mp hz
    exact ⟨x,hPV _ hx,y,hPV _ hy,hp⟩))
  have hXA := hsub X (hist.relations X (by
    intro z hz
    obtain ⟨x,hx,y,hy,hp⟩ := (hX z).mp hz
    exact ⟨x,hS _ hx,y,hQV _ hy,hp⟩))
  have hRU := hr i hiu P hPU R hRA hp.2
  have hXU := hx Q hQU Q hQU X hXA hX
  have hpar := hist.parameters hi hp.1 R
  have hcU := ht i hiu i hiu c (hsub c (hpar.1 _ ho.2.2.2.1)) hci
  exact hc P hPU R hRU c hcU X hXU ⟨fun _ h => hsub _ (hpar.1 _ h),
    fun _ h => hsub _ (hpar.2 _ h)⟩ (hA X hXA) ho

end Michael.Internal
