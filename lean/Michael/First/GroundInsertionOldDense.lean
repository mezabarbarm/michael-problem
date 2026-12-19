module

public import Michael.First.GroundInsertionOldMajorant

/-! # Reducing the list bound to density inside the ground

The residual density problem mentions neither the extension nor
the output map. In particular it asks for *one and the same* r
for all label sequences in an entire stronger condition, not
separate bounds for individual points of a generic compactum. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Control exactly the coordinates indexed by addresses passing all tests. -/
def groundAddressBound (I d r y : M) : Prop :=
  ∀ s k, graphAt d s k → groundAddressPasses I s → groundLabelBelow y k r k

def groundAddressBoundF (I d r y : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let s := (Fin.last n).castSucc
  let k := Fin.last (n+1)
  allQ (allQ (impQ (graphAtF (l d) s k)
    (impQ (groundAddressPassesF (l I) s) (groundLabelBelowF (l y) k (l r) k))))

theorem realize_groundAddressBound (I d r y : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundAddressBoundF I d r y).Realize env v ↔ groundAddressBound (v I) (v d) (v r) (v y) := by
  simp only [groundAddressBoundF,groundAddressBound,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,
    realize_groundAddressPasses,realize_groundLabelBelow,Fin.snoc_last,Fin.snoc_castSucc]

def groundAddressDense (w A d D R f : M) : Prop :=
  ∀ I, groundAddressLists w A f I → ∀ P, belongs P D →
    ∃ Q r, graphAt R Q P ∧ functionGraph r w w ∧ ∀ y, belongs y Q → groundAddressBound I d r y

variable [M ⊨ ZFC.theory] {w A d X D R f I : M} {G : Set M}

theorem GroundGeneric.bound_passing_addresses (hg : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R) (hd : groundAddressDense w A d D R f)
    (hI : groundAddressLists w A f I)
    {y : hg.Extension H.order.preorder} (hy : hg.realizesLabel H y) :
    ∃ r, functionGraph r w w ∧ ∀ s k, graphAt d s k → groundAddressPasses I s →
      groundLabelBelow y (hg.embed H.order k) (hg.embed H.order r) (hg.embed H.order k) := by
  let _ := hg.zfc H.order
  let φ : Code 4 := exQ (functionGraphF 4 0 0 ⊓ allQ (impQ (belongsF 5 3)
    (groundAddressBoundF 1 2 4 5)))
  obtain ⟨B,hB⟩ := ground_separate D φ ![w,I,d]
  simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionGraph,
    realize_belongs,realize_groundAddressBound] at hB
  change ∀ Q, belongs Q B ↔ belongs Q D ∧ ∃ r, functionGraph r w w ∧
    ∀ y, belongs y Q → groundAddressBound I d r y at hB
  have den : groundDense D R B := by
    refine ⟨fun _ h => ((hB _).mp h).1,?_⟩
    intro P hP
    obtain ⟨Q,r,hQ,hr,hall⟩ := hd I hI P hP
    exact ⟨Q,(hB Q).mpr ⟨((H.2.2.at_iff Q P).mp hQ).1,r,hr,hall⟩,hQ⟩
  obtain ⟨Q,hQ,hQB⟩ := hg.meet B den
  obtain ⟨_,r,hr,hall⟩ := (hB Q).mp hQB
  refine ⟨r,hr,?_⟩
  intro s k hsk hs x v hx hv
  have hk := H.1.index.1.value (H.1.indexDomain.domain hsk) hsk
  obtain ⟨x,_,rfl⟩ := (hg.belongs_embed_iff H.order x w).mp
    (hy.1.value ((hg.embed_mem H.order k w).mpr hk) hx)
  obtain ⟨P,hP,hfix⟩ := (hy.2 k hk x).mp hx
  obtain ⟨U,hU,hUQ,hUP⟩ := hg.directed hQ hP
  obtain ⟨z,hz⟩ := ((H.2.1 U).mp (hg.domain hU)).2.1
  have hq := ((H.2.2.at_iff U Q).mp hUQ).2.2 _ hz
  have hp := ((H.2.2.at_iff U P).mp hUP).2.2 _ hz
  exact hg.embed_below H.order (hall z hq s k hsk hs) _ _
    ((hg.embed_graph H.order z k x).mpr (hfix z hp)) hv

/-- A density theorem for old binary lists, for a single ground width,
suffices for the full list bound in the first generic extension. -/
theorem GroundGeneric.labelListBound_of_address_dense [Countable M]
    (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (hf : groundWidth w f) (hd : groundAddressDense w A d D R f) (a : M) :
    hg.labelListBound H a := by
  intro C y B W S F K hy hmap hK
  obtain ⟨g,hg',hcap⟩ := hg.old_address_lists H hf hmap
  refine ⟨_,hg.embed_width H.order hg',?_⟩
  intro Y hY
  obtain ⟨I,hI,hpass⟩ := hcap Y hY
  obtain ⟨r,hr,hbound⟩ := hg.bound_passing_addresses H hd hI hy
  obtain ⟨h,hh,hbound'⟩ := hg.old_output_majorant H hmap hr hbound
  refine ⟨h,hh,?_⟩
  intro x hx htest
  obtain ⟨b,hbx⟩ := (hK x).mp hx
  exact hbound' b x hbx (hpass b x hbx htest)

end Michael.Internal
