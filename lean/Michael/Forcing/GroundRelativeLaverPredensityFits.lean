module

public import Michael.Forcing.GroundRelativeLaverPredensityCover

/-!
# An internal predicate for a word being captured at a condition

The predicate is stated just on the ground tables. It follows from a
localized two-level bound; at a state of the recursion it implies the
corresponding assertion about each letter in every relevant generic.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {τ σ c e x d t T H J D F a : M} {G : Set M} {hz : forcingOrder Q Z e}

def groundWordFits (w B Z J H d s : M) : Prop :=
  ∃ T, graphAt J s T ∧ ∀ i, belongs i w → ∀ K, graphAt H i K →
    ∀ r y, groundDecision Z d B T i r y → belongs y K

def groundWordFitsF {n : ℕ} (w B Z J H d s : Fin n) : Code n :=
  groundReindex (exQ (graphAtF 3 6 7 ⊓ allQ (impQ (belongsF 8 0)
    (allQ (impQ (graphAtF 4 8 9) (allQ (allQ
      (impQ (groundDecisionF 2 5 1 7 8 10 11) (belongsF 11 9)))))))))
    ![w,B,Z,J,H,d,s]

theorem realize_groundWordFits {n : ℕ} (w B Z J H d s : Fin n)
    (v : Empty → M) (z : Fin n → M) :
    (groundWordFitsF w B Z J H d s).Realize v z ↔
      groundWordFits (z w) (z B) (z Z) (z J) (z H) (z d) (z s) := by
  simp only [groundWordFitsF,groundWordFits,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_groundDecision]
  rfl

omit [M ⊨ ZFC.theory] in
theorem groundWordCover.fits (h : groundWordCover w B R Z T H τ t c)
    (hτ : GroundProjection τ Q Z P R) (hR : preorderOn P R) (hZ : preorderOn Q Z)
    (hsT : graphAt J s T) (hda : graphAt τ d a) (hdt : graphAt Z d t)
    (hac : graphAt R a c) : groundWordFits w B Z J H d s := by
  refine ⟨T,hsT,?_⟩
  intro i hi K hK r y hr
  obtain ⟨u,_,hru,_⟩ := hτ.graph.2 r (hZ.2.1 _ _ hr.1).1
  have huc := hR.2.2 _ _ _ (hτ.mono hru hda hr.1) hac
  exact Classical.byContradiction (fun hn => h u huc
    ⟨i,K,r,y,hi,hK,hru,⟨hZ.2.2 _ _ _ hr.1 hdt,hr.2⟩,hn⟩)

theorem groundWordFits.read (h : groundWordFits w B Z J H d s)
    (family : groundWordTables hz σ S L w b B W D F J)
    (hσ : GroundProjection σ S L Q Z) (hl : preorderOn S L)
    {N : GroundName Q} (hsN : graphAt F s N.val)
    (hg : GroundGeneric Q Z G) (hd : d ∈ G)
    (ha : graphAt σ s a) (hag : a ∈ G) :
    ∀ i, belongs i w → ∀ K, graphAt H i K → ∀ y,
      graphAt (hg.interpret hz.preorder N) (hg.embed hz i) y → belongs y (hg.embed hz K) := by
  let _ := hg.zfc hz
  obtain ⟨T,hsT,hfit⟩ := h
  obtain ⟨Q',Z',f⟩ := hσ.factor hl hg hz
  have hv := family.read s a ha N hsN G hg hag _ _ f
  intro i hi K hK y hiy
  obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff hz y B).mp
    (hv.1.value ((hg.embed_mem hz i w).mpr hi) hiy)
  obtain ⟨p,hp,hval⟩ := (hg.value_iff hz N i y).mp hiy
  obtain ⟨r,hr,hrd,hrp⟩ := hg.directed hd hp
  have hval' : hz.decidesValue r N i y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![N.val,(hz.check i).val,(hz.check y).val]) hval hz.preorder hrp
  exact (hg.embed_mem hz y K).mpr (hfit i hi K hK r y
    ⟨hrd,hy,(family.exactAt s N hsN T hsT r (hg.domain hr) i hi y hy).mpr hval'⟩)

end Michael.Internal
