module

public import Michael.Forcing.BasisCompact
public import Michael.Forcing.ExtensionalQuantifiers

/-! Internal open sets for a named basis and their Boolean representation. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

variable {M : Type*} [language.Structure M]

def openFromBasis (U B A : M) : Prop :=
  isSubset U B ∧ ∀ x,belongs x U → ∃ V,belongs V A ∧ belongs x V ∧ isSubset V U

def compactFromBasis (K B A w : M) : Prop :=
  ∀ F,(∀ U,belongs U F → openFromBasis U B A) → covers K F →
    ∃ G,isSubset G F ∧ finiteSet G w ∧ covers K G

end Michael.Internal

namespace Michael.Forcing

open Michael.Internal Michael.First

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def openFromBasisValue (U B A : BVSet.{0,0} C) : C :=
  subsetValue U B ⊓ ⨅ x : BVSet.{0,0} C,(x ∈ᴮ U) ⇨
    ⨆ V : BVSet.{0,0} C,(V ∈ᴮ A) ⊓ ((x ∈ᴮ V) ⊓ subsetValue V U)

theorem basis_local_extensional (U A : BVSet.{0,0} C) :
    Extensional (fun x : BVSet.{0,0} C =>
      (x ∈ᴮ U) ⇨ ⨆ V : BVSet.{0,0} C,(V ∈ᴮ A) ⊓ ((x ∈ᴮ V) ⊓ subsetValue V U)) :=
  extensional_imp (extensional_mem_left U)
    (extensional_sup fun V => extensional_meet (fun _ _ => inf_le_right)
      (extensional_meet (extensional_mem_left V) (fun _ _ => inf_le_right)))

theorem basis_witness_extensional (U A x : BVSet.{0,0} C) :
    Extensional (fun V : BVSet.{0,0} C => (V ∈ᴮ A) ⊓ ((x ∈ᴮ V) ⊓ subsetValue V U)) :=
  extensional_meet (extensional_mem_left A)
    (extensional_meet (extensional_mem_right x) (subsetValue_extensional_left U))

theorem openFromBasisValue_quotient (J : Order.Ideal C) [J.IsPrime] (U B A : BVSet.{0,0} C) :
    openFromBasis (quotientName J U) (quotientName J B) (quotientName J A) ↔
      openFromBasisValue U B A ∉ J := by
  rw [openFromBasisValue,accepted_inf]
  constructor
  · rintro ⟨hsub,hlocal⟩
    refine ⟨(subsetValue_quotient J U B).mp hsub,?_⟩
    apply (accepted_forall_extensional J (basis_local_extensional U A)).mpr
    intro x
    apply (accepted_imp J).mpr
    intro hx
    obtain ⟨V,hVA,hxV,hVU⟩ := hlocal (quotientName J x) ((belongs_quotientName J x U).mpr hx)
    obtain ⟨V,rfl⟩ := quotientName_surjective J V
    apply (accepted_exists_extensional J (basis_witness_extensional U A x)).mpr
    exact ⟨V,accepted_meet J ((belongs_quotientName J V A).mp hVA)
      (accepted_meet J ((belongs_quotientName J x V).mp hxV) ((subsetValue_quotient J V U).mp hVU))⟩
  · rintro ⟨hsub,hlocal⟩
    refine ⟨(subsetValue_quotient J U B).mpr hsub,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    have hs := (accepted_imp J).mp
      ((accepted_forall_extensional J (basis_local_extensional U A)).mp hlocal x)
      ((belongs_quotientName J x U).mp hx)
    obtain ⟨V,hV⟩ := (accepted_exists_extensional J (basis_witness_extensional U A x)).mp hs
    obtain ⟨hVA,h⟩ := (accepted_inf J).mp hV
    obtain ⟨hxV,hVU⟩ := (accepted_inf J).mp h
    exact ⟨quotientName J V,(belongs_quotientName J V A).mpr hVA,
      (belongs_quotientName J x V).mpr hxV,(subsetValue_quotient J V U).mpr hVU⟩

noncomputable def cylinderBasis (C : Type) [CompleteBooleanAlgebra C] : BVSet.{0,0} C :=
  BVSet.mk CylinderWord cylinderName (fun _ => ⊤)

theorem cylinderBasis_local (U x : BVSet.{0,0} C) :
    (⨆ V : BVSet.{0,0} C,(V ∈ᴮ cylinderBasis C) ⊓ ((x ∈ᴮ V) ⊓ subsetValue V U)) =
      (x ∈ᴮ graphSpace C) ⊓ ⨆ s : CylinderWord,cylinder x s ⊓ subsetValue (cylinderName s) U := by
  rw [← boundedExists_eq_iSup_mem
    (extensional_meet (extensional_mem_right x) (subsetValue_extensional_left U))]
  simp only [cylinderBasis,boundedExists,mk_index,mk_weight,mk_child,top_inf_eq,
    mem_cylinderName,inf_iSup_eq,inf_assoc]

theorem openFromBasisValue_cylinders (U : BVSet.{0,0} C) :
    openFromBasisValue U (graphSpace C) (cylinderBasis C) = basisOpenValue U := by
  unfold openFromBasisValue basisOpenValue
  simp only [cylinderBasis_local]
  apply le_antisymm
  · apply inf_le_inf le_rfl
    apply iInf_mono
    intro x
    exact himp_le_himp le_rfl inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf
    intro x
    rw [le_himp_iff]
    exact le_inf
      ((inf_le_inf inf_le_left le_rfl).trans (subsetValue_apply _ _ x))
      ((inf_le_inf (inf_le_right.trans (iInf_le _ x)) le_rfl).trans himp_inf_le)

theorem basisOpenValue_quotient (J : Order.Ideal C) [J.IsPrime] (U : BVSet.{0,0} C) :
    openFromBasis (quotientName J U) (quotientName J (graphSpace C))
      (quotientName J (cylinderBasis C)) ↔ basisOpenValue U ∉ J := by
  rw [← openFromBasisValue_cylinders]
  exact openFromBasisValue_quotient J U (graphSpace C) (cylinderBasis C)

theorem basisOpenValue_extensional : Extensional (basisOpenValue (C := C)) := by
  intro U V
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,ho⟩ := (accepted_inf J).mp hr
  apply (basisOpenValue_quotient J V).mp
  rw [← (quotientName_eq J U V).mpr he]
  exact (basisOpenValue_quotient J U).mpr ho

theorem compact_basis_quotient (K : BVSet.{0,0} C)
    (hreal : ∀ x,(x ∈ᴮ K) ≤ (x ∈ᴮ graphSpace C))
    (hcompact : ∀ (s : ℕ → CylinderWord) (w : ℕ → C) (r : C),
      (∀ x,r ⊓ (x ∈ᴮ K) ≤ ⨆ n,w n ⊓ cylinder x (s n)) →
      r ≤ ⨆ N,finiteCoverValue K s w N)
    (J : Order.Ideal C) [J.IsPrime] :
    compactFromBasis (quotientName J K) (quotientName J (graphSpace C))
      (quotientName J (cylinderBasis C)) (quotientName J BVSet.omega) := by
  intro F hopen hcov
  obtain ⟨F,rfl⟩ := quotientName_surjective J F
  let o : C := ⨅ U : BVSet.{0,0} C,(U ∈ᴮ F) ⇨ basisOpenValue U
  have ho : o ∉ J := by
    apply (accepted_forall_extensional J
      (extensional_imp (extensional_mem_left F) basisOpenValue_extensional)).mpr
    intro U
    apply (accepted_imp J).mpr
    intro hU
    exact (basisOpenValue_quotient J U).mp
      (hopen (quotientName J U) ((belongs_quotientName J U F).mpr hU))
  let r := coversValue K F ⊓ o
  have hr : r ∉ J := accepted_meet J ((coversValue_quotient J K F).mp hcov) ho
  have hle : r ≤ finiteSubcoverValue K F :=
    basis_finite_subcover K hreal hcompact F r inf_le_left (fun U =>
      (inf_le_inf (inf_le_right.trans (iInf_le _ U)) le_rfl).trans himp_inf_le)
  exact (finiteSubcover_quotient J K F).mpr (fun h => hr (J.lower hle h))

end Michael.Forcing
