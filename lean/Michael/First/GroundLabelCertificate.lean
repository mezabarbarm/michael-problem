module

public import Michael.First.GroundLabelWide

/-!
# Splitting certificates for an unbounded projection

Every active block contains a sample and has extensions with one
arbitrarily large digit at a fixed coordinate beyond the block.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelExtends (b c : M) : Prop :=
  ∀ x z, groundLabelCell c x z → groundLabelCell b x z

def groundLabelExtendsF (b c : Fin n) : Code n :=
  allQ (allQ (impQ (groundLabelCellF c.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundLabelCellF b.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundLabelExtends (b c : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelExtendsF b c).Realize env vec ↔ groundLabelExtends (vec b) (vec c) := by
  simp only [groundLabelExtendsF, groundLabelExtends, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_groundLabelCell, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelJump (w X b c k j : M) : Prop :=
  groundLabelExtends b c ∧ (∀ l, groundLabelBlock w c l → belongs k l) ∧ ∀ x z, belongs x X →
    belongs z X → groundLabelCell c x z → ∀ a, graphAt x k a → belongs j a

def groundLabelJumpF (w X b c k j : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  groundLabelExtendsF b c ⊓ (allQ (impQ (groundLabelBlockF w.castSucc c.castSucc (Fin.last n))
    (belongsF k.castSucc (Fin.last n))) ⊓ allQ (allQ (impQ (belongsF (Fin.last n).castSucc
    X.castSucc.castSucc) (impQ (belongsF (Fin.last (n+1)) X.castSucc.castSucc) (impQ
    (groundLabelCellF c.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (allQ (impQ
    (graphAtF (Fin.last n).castSucc.castSucc (l3 k) (Fin.last (n+2))) (belongsF (l3 j) (Fin.last
    (n+2))))))))))

theorem realize_groundLabelJump (w X b c k j : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelJumpF w X b c k j).Realize env vec ↔ groundLabelJump (vec w) (vec X) (vec b) (vec
      c) (vec k) (vec j) := by
  simp only [groundLabelJumpF, groundLabelJump, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelExtends,
    realize_groundLabelBlock, realize_belongs, realize_groundLabelCell, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCertificate (w X R p T U : M) : Prop :=
  isSubset U T ∧ (∃ b, belongs b U) ∧ ∀ b, belongs b U → (∃ x z, groundLabelWidens X R p b x z) ∧
    ∀ m, groundLabelBlock w b m → ∃ k, belongs k w ∧ isSubset m k ∧ ∀ j, belongs j w → ∃ c,
    belongs c U ∧ groundLabelJump w X b c k j

def groundLabelCertificateF (w X R p T U : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  isSubsetF U T ⊓ (exQ (belongsF (Fin.last n) U.castSucc) ⊓ allQ (impQ (belongsF (Fin.last n)
    U.castSucc) ((exQ (exQ (groundLabelWidensF (l3 X) (l3 R) (l3 p) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc (Fin.last (n+2)))) ⊓ allQ (impQ (groundLabelBlockF
    w.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (exQ (belongsF (Fin.last (n+2))
    (l3 w) ⊓ (isSubsetF (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓ allQ (impQ (belongsF
    (Fin.last (n+3)) (l4 w)) (exQ (belongsF (Fin.last (n+4)) (l5 U) ⊓ groundLabelJumpF (l5 w) (l5
    X) (l4 (Fin.last n)) (Fin.last (n+4)) (Fin.last (n+2)).castSucc.castSucc (Fin.last
    (n+3)).castSucc)))))))))))

theorem realize_groundLabelCertificate (w X R p T U : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCertificateF w X R p T U).Realize env vec ↔ groundLabelCertificate (vec w) (vec X)
      (vec R) (vec p) (vec T) (vec U) := by
  simp only [groundLabelCertificateF, groundLabelCertificate, exQ, allQ, impQ,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_isSubset, realize_belongs, realize_groundLabelWidens,
    realize_groundLabelBlock, realize_groundLabelJump, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelLarge (w X R p : M) : Prop :=
  ∀ f, belongs f X → ∃ x z, belongs x X ∧ belongs z X ∧ atomLookup R p x z ∧ groundLabelEscapes x
    f w

def groundLabelLargeF (w X R p : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) X.castSucc) (exQ (exQ (belongsF (Fin.last (n+1)).castSucc (l3
    X) ⊓ (belongsF (Fin.last (n+2)) (l3 X) ⊓ (atomLookupF (l3 R) (l3 p) (Fin.last (n+1)).castSucc
    (Fin.last (n+2)) ⊓ groundLabelEscapesF (Fin.last (n+1)).castSucc (Fin.last
    n).castSucc.castSucc (l3 w)))))))

theorem realize_groundLabelLarge (w X R p : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLargeF w X R p).Realize env vec ↔ groundLabelLarge (vec w) (vec X) (vec R) (vec p)
      := by
  simp only [groundLabelLargeF, groundLabelLarge, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_atomLookup, realize_groundLabelEscapes, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X A d R p T U b c s t k m l x z x' z' j a : M}

theorem groundLabelBlock.unique (hm : groundLabelBlock w b m) (hl : groundLabelBlock w b l) :
    m = l := by
  obtain ⟨s,t,hb,hs,_⟩ := hm
  obtain ⟨_,_,hb',hs',_⟩ := hl
  obtain ⟨rfl,rfl⟩ := hb.inj hb'
  exact hs.domain_unique hs'

theorem groundLabelBlocks.cut (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hm : belongs m w) (hx : belongs x X) (hz : belongs z X) :
    ∃ b, belongs b T ∧ groundLabelBlock w b m ∧ groundLabelCell b x z := by
  obtain ⟨s,⟨i,_,hs⟩,hs'⟩ := groundFiniteSequence.restrict ((hX _).mp hx)
    (hw.transitive _ hm) hm
  obtain ⟨t,⟨j,_,ht⟩,ht'⟩ := groundFiniteSequence.restrict ((hX _).mp hz)
    (hw.transitive _ hm) hm
  obtain ⟨_,hsi⟩ := hs'.1
  obtain ⟨_,htj⟩ := ht'.1
  obtain rfl := hsi.domain_unique hs
  obtain rfl := htj.domain_unique ht
  obtain ⟨b,hb⟩ := pairCode_exists s t
  have hm' : groundLabelBlock w b m := ⟨s,t,hb,hs,ht⟩
  exact ⟨b,(hT _).mpr ⟨m,hm,hm'⟩,hm',s,t,hb,hs'.2,ht'.2⟩

theorem groundLabelCell.agree (hX : groundFunctions X w w) (hm : groundLabelBlock w b m)
    (hx : belongs x X) (hz : belongs z X) (hx' : belongs x' X) (hz' : belongs z' X)
    (h : groundLabelCell b x z) (h' : groundLabelCell b x' z') :
    samePrefix x x' m ∧ samePrefix z z' m := by
  obtain ⟨s,t,hb,hs,ht⟩ := hm
  obtain ⟨_,_,hb',hsx,htz⟩ := h
  obtain ⟨_,_,hb'',hsx',htz'⟩ := h'
  obtain ⟨rfl,rfl⟩ := hb.inj hb'
  obtain ⟨rfl,rfl⟩ := hb.inj hb''
  have aux {u v a : M} (ha : functionGraph a m w)
      (hu : belongs u X) (hv : belongs v X) (hau : isSubset a u) (hav : isSubset a v) :
      samePrefix u v m := by
    have hu' : groundRestriction a u m := ⟨⟨w,ha⟩,hau⟩
    have hv' : groundRestriction a v m := ⟨⟨w,ha⟩,hav⟩
    exact fun i hi b => (hu'.at_iff ⟨w,(hX _).mp hu⟩ hi b).symm.trans
      (hv'.at_iff ⟨w,(hX _).mp hv⟩ hi b)
  exact ⟨aux hs hx hx' hsx hsx',aux ht hz hz' htz htz'⟩

theorem groundLabelCell.transfer (hm : groundLabelBlock w b m)
    (h : groundLabelCell b x z) (hx : samePrefix x x' m) (hz : samePrefix z z' m) :
    groundLabelCell b x' z' := by
  obtain ⟨s,t,hb,hs,ht⟩ := hm
  obtain ⟨_,_,hb',hsx,htz⟩ := h
  obtain ⟨rfl,rfl⟩ := hb.inj hb'
  exact ⟨s,t,hb,hx.symm.subset_graph hs hsx,hz.symm.subset_graph ht htz⟩

theorem groundLabelCell.extends (hX : groundFunctions X w w)
    (hm : groundLabelBlock w b m) (hl : groundLabelBlock w c l)
    (hml : isSubset m l) (hx : belongs x X) (hz : belongs z X)
    (hb : groundLabelCell b x z) (hc : groundLabelCell c x z) : groundLabelExtends b c := by
  obtain ⟨s,t,hb',hs,ht⟩ := hm
  obtain ⟨u,v,hc',hu,hv⟩ := hl
  obtain ⟨_,_,hb'',hsx,htz⟩ := hb
  obtain ⟨_,_,hc'',hux,hvz⟩ := hc
  obtain ⟨rfl,rfl⟩ := hb'.inj hb''
  obtain ⟨rfl,rfl⟩ := hc'.inj hc''
  have hs' : groundRestriction s x m := ⟨⟨w,hs⟩,hsx⟩
  have ht' : groundRestriction t z m := ⟨⟨w,ht⟩,htz⟩
  have hsu := (hs'.nested ⟨⟨w,hu⟩,hux⟩ ⟨w,(hX _).mp hx⟩ hml).2
  have htv := (ht'.nested ⟨⟨w,hv⟩,hvz⟩ ⟨w,(hX _).mp hz⟩ hml).2
  rintro x' z' ⟨_,_,hc''',hux',hvz'⟩
  obtain ⟨rfl,rfl⟩ := hc'.inj hc'''
  exact ⟨s,t,hb',fun q hq => hux' _ (hsu q hq),fun q hq => hvz' _ (htv q hq)⟩

theorem groundLabelCore.jump (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hc : groundLabelCore w X R p T b x z)
    (hm : groundLabelBlock w b m) (hmk : isSubset m k) (hl : belongs l w)
    (hkl : belongs k l) (ha : graphAt x k a) (hja : belongs j a) :
    ∃ c, belongs c T ∧ groundLabelWide w X R p c ∧ groundLabelBlock w c l ∧
      groundLabelCell c x z ∧ groundLabelJump w X b c k j := by
  obtain ⟨⟨hx,hz,_,hb⟩,hcore⟩ := hc
  obtain ⟨c,hc,hl',hcell⟩ := hT.cut hw hX hl hx hz
  have hml : isSubset m l := fun u hu => (hw.member_ordinal hl).1 _ hkl _ (hmk _ hu)
  refine ⟨c,hc,hcore _ hc hcell,hl',hcell,hb.extends hX hm hl' hml hx hz hcell,
    fun _ h' => hl'.unique h' ▸ hkl,?_⟩
  intro x' z' hx' hz' hc' a' ha'
  have he := (hcell.agree hX hl' hx hz hx' hz' hc').1
  exact ((hX _).mp hx).single (hw.transitive _ hl _ hkl) ha ((he k hkl a').mpr ha') ▸ hja

theorem groundLabelLarge.certificate_at (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (h : groundLabelLarge w X R p) :
    ∀ b, belongs b T → (∀ x z, groundLabelCell b x z) →
      ∃ U, belongs b U ∧ groundLabelCertificate w X R p T U := by
  obtain ⟨U,hU⟩ := ground_separate T (groundLabelWideF 0 1 2 3 4) ![w,X,R,p]
  simp only [realize_groundLabelWide] at hU
  intro b hb hcell
  have hb' : groundLabelWide w X R p b := by
    intro f hf
    obtain ⟨x,z,hx,hz,hL,he⟩ := h f hf
    exact ⟨x,z,⟨hx,hz,hL,hcell _ _⟩,he⟩
  refine ⟨U,(hU _).mpr ⟨hb,hb'⟩,fun _ h' => ((hU _).mp h').1,⟨b,(hU _).mpr ⟨hb,hb'⟩⟩,?_⟩
  intro s hs
  obtain ⟨hs',hsw⟩ := (hU _).mp hs
  constructor
  · obtain ⟨e,hew,_⟩ := hw.1.1
    obtain ⟨f,hf,_⟩ := ground_definable_function w w (sameF 2 0) ![e] (fun _ a => a = e)
      (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨e,rfl,fun _ h => h⟩)
      (fun _ _ _ h => h.symm ▸ hew)
    obtain ⟨x,z,hxz,_⟩ := hsw f ((hX _).mpr hf)
    exact ⟨x,z,hxz⟩
  · intro m hm
    obtain ⟨_,hmw,hm'⟩ := (hT _).mp hs'
    obtain rfl := hm.unique hm'
    obtain ⟨k,hk,hmk,hjump⟩ := groundLabelWide.split hw hX hT hs' hsw hmw
    refine ⟨k,hk,hmk,?_⟩
    intro j hj
    obtain ⟨x,z,a,hc,ha,hja⟩ := hjump j hj
    obtain ⟨l,hl,hkl⟩ := hw.1.2 k hk
    obtain ⟨c,hct,hcw,_,_,hc'⟩ := hc.jump hw hX hT hm hmk hl ((hkl _).mpr (.inr rfl)) ha hja
    exact ⟨c,(hU _).mpr ⟨hct,hcw⟩,hc'⟩

theorem groundLabelLarge.certificate (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (h : groundLabelLarge w X R p) :
    ∃ U, groundLabelCertificate w X R p T U := by
  obtain ⟨b,hb,hcell⟩ := hT.root hw
  obtain ⟨U,_,hu⟩ := h.certificate_at hw hX hT b hb hcell
  exact ⟨U,hu⟩

end Michael.Internal
