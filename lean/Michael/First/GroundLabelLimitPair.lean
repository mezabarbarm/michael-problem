module

public import Michael.First.GroundLabelChain

/-!
# Limits of a sequence of nested finite blocks

For every index, a later block supplies the digit in each coordinate.
The limit realizes every visited block and thus belongs to the closed
section. Jumps at successive steps defeat the prescribed bound.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelReadingAt (w X g i a d : M) : Prop :=
  ∃ l c u v, belongs l w ∧ belongs i l ∧ graphAt g l c ∧ belongs u X ∧ belongs v X ∧
    groundLabelCell c u v ∧ graphAt u i a ∧ graphAt v i d

def groundLabelReadingAtF (w X g i a d : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (belongsF (l3 (Fin.last n)) (l4 w) ⊓ (belongsF (l4 i) (l3 (Fin.last n)) ⊓
    (graphAtF (l4 g) (l3 (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc ⊓ (belongsF (Fin.last
    (n+2)).castSucc (l4 X) ⊓ (belongsF (Fin.last (n+3)) (l4 X) ⊓ (groundLabelCellF (Fin.last
    (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3)) ⊓ (graphAtF (Fin.last
    (n+2)).castSucc (l4 i) (l4 a) ⊓ graphAtF (Fin.last (n+3)) (l4 i) (l4 d)))))))))))

theorem realize_groundLabelReadingAt (w X g i a d : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadingAtF w X g i a d).Realize env vec ↔ groundLabelReadingAt (vec w) (vec X)
      (vec g) (vec i) (vec a) (vec d) := by
  simp only [groundLabelReadingAtF, groundLabelReadingAt, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_graphAt, realize_groundLabelCell,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSectionClosed (w X R p : M) : Prop :=
  ∀ x z, belongs x X → belongs z X → (∀ m, belongs m w → ∃ u v, belongs u X ∧ belongs v X ∧
    atomLookup R p u v ∧ samePrefix x u m ∧ samePrefix z v m) → atomLookup R p x z

def groundLabelSectionClosedF (w X R p : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (impQ (belongsF (Fin.last n).castSucc X.castSucc.castSucc) (impQ (belongsF (Fin.last
    (n+1)) X.castSucc.castSucc) (impQ (allQ (impQ (belongsF (Fin.last (n+2)) (l3 w)) (exQ (exQ
    (belongsF (Fin.last (n+3)).castSucc (l5 X) ⊓ (belongsF (Fin.last (n+4)) (l5 X) ⊓ (atomLookupF
    (l5 R) (l5 p) (Fin.last (n+3)).castSucc (Fin.last (n+4)) ⊓ (samePrefixF (l4 (Fin.last n))
    (Fin.last (n+3)).castSucc (Fin.last (n+2)).castSucc.castSucc ⊓ samePrefixF (l3 (Fin.last
    (n+1))) (Fin.last (n+4)) (Fin.last (n+2)).castSucc.castSucc)))))))) (atomLookupF
    R.castSucc.castSucc p.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))))

theorem realize_groundLabelSectionClosed (w X R p : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSectionClosedF w X R p).Realize env vec ↔ groundLabelSectionClosed (vec w) (vec X)
      (vec R) (vec p) := by
  simp only [groundLabelSectionClosedF, groundLabelSectionClosed, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_atomLookup, realize_samePrefix,
    Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X R p T U F f g b c k m i j x z a d : M}

theorem groundLabelReadingAt.agree (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hg : functionGraph g w T)
    (hc : ∀ i, belongs i w → groundLabelChainAt w g i)
    (h : groundLabelReadingAt w X g i a d) (hb : graphAt g j b)
    (hm : groundLabelBlock w b m) (hi : belongs i m)
    (hx : belongs x X) (hz : belongs z X) (hcell : groundLabelCell b x z) :
    graphAt x i a ∧ graphAt z i d := by
  obtain ⟨l,c,u,v,hl,hil,hlc,hu,hv,hc',ha,hd⟩ := h
  have hj := functionOn.domain (f := g) (A := w) ⟨T,hg⟩ hb
  rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hl)
      with hjl | rfl | hlj
  · have hbc := (hc _ hl c hlc).2 j b hjl hb
    obtain ⟨hux,hvz⟩ := (hbc _ _ hc').agree hX hm hu hv hx hz hcell
    exact ⟨(hux i hi _).mp ha,(hvz i hi _).mp hd⟩
  · obtain rfl := hg.single hj hb hlc
    obtain ⟨hux,hvz⟩ := hc'.agree hX hm hu hv hx hz hcell
    exact ⟨(hux i hi _).mp ha,(hvz i hi _).mp hd⟩
  · have hcb := (hc _ hj b hb).2 l c hlj hlc
    obtain ⟨n,_,hn⟩ := (hT c).mp (hg.value hl hlc)
    have hin := (hc _ hl c hlc).1 n hn i hil
    obtain ⟨hux,hvz⟩ := hc'.agree hX hn hu hv hx hz (hcb _ _ hcell)
    exact ⟨(hux i hin _).mp ha,(hvz i hin _).mp hd⟩

theorem groundLabelCertificate.limit (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (h : groundLabelCertificate w X R p T U)
    (hg : functionGraph g w U) (hc : ∀ i, belongs i w → groundLabelChainAt w g i) :
    ∃ x z, belongs x X ∧ belongs z X ∧ ∀ i b, graphAt g i b → groundLabelCell b x z := by
  have read (i : M) (hi : belongs i w) : ∃ a d, groundLabelReadingAt w X g i a d := by
    obtain ⟨l,hl,hil⟩ := hw.1.2 _ hi
    obtain ⟨c,hc',hlc,_⟩ := hg.2 l hl
    obtain ⟨u,v,hu,hv,_,hcell⟩ := (h.2.2 c hc').1
    obtain ⟨a,_,ha,_⟩ := ((hX _).mp hu).2 i hi
    obtain ⟨d,_,hd,_⟩ := ((hX _).mp hv).2 i hi
    exact ⟨a,d,l,c,u,v,hl,(hil _).mpr (.inr rfl),hlc,hu,hv,hcell,ha,hd⟩
  obtain ⟨x,hx,hread⟩ := ground_uniformize w
    (exQ (groundLabelReadingAtF 0 1 2 3 4 5)) ![w,X,g] (by
      intro i hi
      simp only [exQ,BoundedFormula.realize_ex,realize_groundLabelReadingAt]
      exact read _ hi)
  simp only [exQ,BoundedFormula.realize_ex,realize_groundLabelReadingAt] at hread
  obtain ⟨z,hz,hread'⟩ := ground_uniformize w
    (exQ (graphAtF 0 4 6 ⊓ groundLabelReadingAtF 1 2 3 4 6 5)) ![x,w,X,g] (by
      intro i hi
      obtain ⟨a,ha,_⟩ := hx.entry hi
      obtain ⟨d,hd⟩ := hread _ _ ha
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundLabelReadingAt]
      exact ⟨d,a,ha,hd⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundLabelReadingAt] at hread'
  have hx' : functionGraph x w w := hx.bounded_by (by
    intro i a ha
    obtain ⟨_,_,_,_,_,_,_,_,hu,_,_,ha',_⟩ := hread i a ha
    exact ((hX _).mp hu).value (hx.domain ha) ha')
  have hz' : functionGraph z w w := hz.bounded_by (by
    intro i d hd
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,_,_,hd'⟩ := hread' i d hd
    exact ((hX _).mp hv).value (hz.domain hd) hd')
  refine ⟨x,z,(hX _).mpr hx',(hX _).mpr hz',?_⟩
  intro j b hb
  have hj := functionOn.domain (f := g) (A := w) ⟨U,hg⟩ hb
  have hbu := hg.value hj hb
  obtain ⟨m,hm,hm'⟩ := (hT _).mp (h.1 _ hbu)
  obtain ⟨u,v,hu,hv,_,hcell⟩ := (h.2.2 _ hbu).1
  have digits (i : M) (hi : belongs i m) :
      ∃ a d, graphAt x i a ∧ graphAt z i d ∧ graphAt u i a ∧ graphAt v i d := by
    obtain ⟨d,hd,_⟩ := hz.entry (hw.transitive _ hm _ hi)
    obtain ⟨a,ha,hread''⟩ := hread' _ _ hd
    exact ⟨a,d,ha,hd,groundLabelReadingAt.agree hw hX hT (hg.widen h.1) hc
      hread'' hb hm' hi hu hv hcell⟩
  apply hcell.transfer hm'
  · intro i hi a
    obtain ⟨b,_,hb',_,hu',_⟩ := digits i hi
    exact ⟨fun h' => ((hX _).mp hu).single (hw.transitive _ hm _ hi) hu' h' ▸ hb',
      fun h' => hx.single hb' h' ▸ hu'⟩
  · intro i hi d
    obtain ⟨_,b,_,hb',_,hv'⟩ := digits i hi
    exact ⟨fun h' => ((hX _).mp hv).single (hw.transitive _ hm _ hi) hv' h' ▸ hb',
      fun h' => hz.single hb' h' ▸ hv'⟩

theorem groundLabelCertificate.large (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (h : groundLabelCertificate w X R p T U)
    (hcl : groundLabelSectionClosed w X R p) : groundLabelLarge w X R p := by
  intro f hf
  obtain ⟨g,hg,hc,hgain⟩ := h.chain hw hX hT hf
  obtain ⟨x,z,hx,hz,hlim⟩ := h.limit hw hX hT hg hc
  refine ⟨x,z,hx,hz,hcl x z hx hz ?_,?_⟩
  · intro i hi
    obtain ⟨b,hb,hb',_⟩ := hg.2 i hi
    obtain ⟨m,_,hm⟩ := (hT b).mp (h.1 _ hb)
    have him := (hc i hi b hb').1 m hm
    obtain ⟨u,v,hu,hv,huv,hcell⟩ := (h.2.2 b hb).1
    obtain ⟨hxu,hzv⟩ := (hlim i b hb').agree hX hm hx hz hu hv hcell
    exact ⟨u,v,hu,hv,huv,fun j hj => hxu _ (him _ hj),fun j hj => hzv _ (him _ hj)⟩
  · intro i hi
    obtain ⟨l,hl,hil⟩ := hw.1.2 _ hi
    obtain ⟨b,_,hb,_⟩ := hg.2 i hi
    obtain ⟨c,_,hc',_⟩ := hg.2 l hl
    obtain ⟨m,k,j,hm,hk,hmk,hj,hjump⟩ := hgain i l b c hil hb hc'
    have him := (hc i hi b hb).1 m hm
    obtain ⟨a,_,ha,_⟩ := ((hX _).mp hx).2 k hk
    have hja := hjump.2.2 x z hx hz (hlim _ _ hc') a ha
    exact ⟨k,hk,fun u hu => hmk _ (him _ hu),fun hle => ground_not_self j (hle a j ha hj j hja)⟩

theorem groundLabelSectionClosed.large_iff (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hcl : groundLabelSectionClosed w X R p) :
    groundLabelLarge w X R p ↔ ∃ U, groundLabelCertificate w X R p T U :=
  ⟨fun h => h.certificate hw hX hT,fun ⟨_,h⟩ => h.large hw hX hT hcl⟩

end Michael.Internal
