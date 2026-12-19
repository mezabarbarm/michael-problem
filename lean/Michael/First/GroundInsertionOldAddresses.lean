module

public import Michael.First.GroundInsertionOldPackets

/-! # One old tree of addresses for every new list

Only binary addresses are thinned to a ground list; the output
alphabet of the generic compactum need not be old. An address is
tested against all its initial segments, including itself. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Every prefix of s lies in the list at the corresponding level. -/
def groundAddressPasses (I s : M) : Prop :=
  ∀ i V u, graphAt I i V → groundRestriction u s i → belongs u V

def groundAddressPassesF (I s : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let V := (Fin.last (n+1)).castSucc
  let u := Fin.last (n+2)
  allQ (allQ (allQ (impQ (graphAtF (l I) i V)
    (impQ (groundRestrictionF u (l s) i) (belongsF u V)))))

theorem realize_groundAddressPasses (I s : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressPassesF I s).Realize env v ↔ groundAddressPasses (v I) (v s) := by
  simp only [groundAddressPassesF,groundAddressPasses,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,
    realize_groundRestriction,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundAddressLists (w A f I : M) : Prop :=
  groundSlalom w f I ∧ ∀ i V, graphAt I i V → ∀ u, belongs u V → belongs u A ∧ functionOn u i

variable [M ⊨ ZFC.theory] {w A d X D R f g a : M} {G : Set M}

theorem groundLabelSpace.address_alphabet (H : groundLabelSpace w A d X) :
    ∃ E, groundLabelAlphabet w A E ∧
      ∀ i V, graphAt E i V → ∀ u, belongs u V ↔ belongs u A ∧ functionOn u i := by
  obtain ⟨e,o,B,_,_,hB,hA⟩ := H.2.1
  obtain ⟨E,hE,he⟩ := ground_uniformize w (groundFunctionsF 2 1 0) ![B] (by
    intro i _
    simp only [realize_groundFunctions]
    exact (ground_functions i B).exists)
  simp only [realize_groundFunctions] at he
  change ∀ i V, graphAt E i V → groundFunctions V i B at he
  refine ⟨E,⟨hE,?_⟩,?_⟩
  · intro i V hV
    have hi := hE.domain hV
    obtain ⟨u,hu,_⟩ := ground_definable_function i B (sameF 2 0) ![e]
      (fun _ x => x = e) (fun _ _ => realize_same _ _ _ _)
      (fun _ _ => ⟨e,rfl,fun _ hx => hx⟩) (fun _ _ x hx => (hB x).mpr (.inl hx))
    exact ⟨fun u h => (hA u).mpr ⟨i,hi,(he i V hV u).mp h⟩,
      (he i V hV).binary_finite H.1 hB hi,u,(he i V hV u).mpr hu⟩
  · intro i V hV u
    rw [he i V hV u]
    constructor
    · exact fun hu => ⟨(hA u).mpr ⟨i,hE.domain hV,hu⟩,B,hu⟩
    · rintro ⟨hu,_,hf⟩
      obtain ⟨j,_,hj⟩ := (hA u).mp hu
      obtain rfl := hf.domain_unique hj
      exact hj

/-- Quantifier order: first choose the width g in the ground, then
allow an arbitrary output list in the intermediate model. The same
ground list I covers all finite addresses of all admitted branches. -/
theorem GroundGeneric.old_address_lists [Countable M] (hg : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R) (hf : groundWidth w f)
    {C y B W S F : hg.Extension H.order.preorder}
    (hmap : groundOutputMap (hg.embed H.order w) (hg.embed H.order A) B (hg.embed H.order d)
      C W (hg.embed H.order a) y S F) :
    ∃ g, groundWidth w g ∧ ∀ Y, groundSlalom (hg.embed H.order w) (hg.embed H.order g) Y →
      ∃ I, groundAddressLists w A f I ∧ ∀ b x, graphAt F b x →
        (∀ i, belongs i (hg.embed H.order w) → groundListAdmits (hg.embed H.order w) Y x i) →
        ∀ s, isSubset (hg.embed H.order s) b → groundAddressPasses I s := by
  let _ := hg.zfc H.order
  obtain ⟨g,hg',hsq⟩ := groundWidth.sqrt H.1.1 hf
  obtain ⟨E,hE,hEa⟩ := H.1.address_alphabet
  obtain ⟨C',D',hp⟩ := hE.packets H.1.1 hg'
  refine ⟨g,hg',?_⟩
  intro Y hY
  obtain ⟨Z,hZ,hraw,hpull⟩ := hmap.pullback_slalom hY
  obtain ⟨I,hI,hsub,hcov⟩ := hg.old_packet_slalom H.order H.laver hp hsq hZ
  refine ⟨I,⟨hI,?_⟩,?_⟩
  · intro i V hv u hu
    obtain ⟨T,hT,_⟩ := hE.1.entry (hI.1.domain hv)
    exact (hEa i T hT u).mp (hsub i V T hv hT u hu)
  · intro b x hbx had s hs i V u hV hu
    have hi := hI.1.domain hV
    have hi' := (hg.embed_mem H.order i w).mpr hi
    obtain ⟨T,hT,_⟩ := hE.1.entry hi
    obtain ⟨U,hU,_⟩ := hZ.1.entry hi'
    obtain ⟨B',hB'⟩ := hu.1
    have hrestr : groundRestriction (hg.embed H.order u) b (hg.embed H.order i) :=
      ⟨⟨_,hg.embed_function H.order hB'⟩,
        fun p h => hs p ((hg.embed_subset H.order u s).mpr hu.2 p h)⟩
    have huU := hpull b x hbx _ hi' (had _ hi') _ hrestr _ hU
    have huA := (hg.embed_mem H.order u A).mp
      ((hmap.coding.words _).mpr ⟨_,hi',hraw _ _ hU _ huU⟩)
    have huT := (hEa i T hT u).mpr ⟨huA,hu.1⟩
    exact (hg.embed_mem H.order u V).mp
      (hcov i T V hT hV U hU _ ((hg.embed_mem H.order u T).mpr huT) huU)

end Michael.Internal
