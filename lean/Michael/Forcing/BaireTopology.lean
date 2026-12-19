module

public import Michael.Forcing.PrefixSets

/-! The cylinder basis and the usual internal topology of Baire space. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

variable {M : Type*} [language.Structure M]

def baireOpen (U B w : M) : Prop :=
  isSubset U B ∧ ∀ f,belongs f U → ∃ m,belongs m w ∧
    ∀ g,belongs g B → samePrefix f g m → belongs g U

def baireCompact (K B w : M) : Prop :=
  ∀ F,(∀ U,belongs U F → baireOpen U B w) → covers K F →
    ∃ G,isSubset G F ∧ finiteSet G w ∧ covers K G

end Michael.Internal

namespace Michael.Forcing

open Michael.First Michael.Internal

variable {C : Type} [CompleteBooleanAlgebra C]

theorem bvEq_le_subsetValue (X Y : BVSet.{0,0} C) : (X =ᴮ Y) ≤ subsetValue X Y := by
  rw [subsetValue_eq_iInf_mem]
  exact le_iInf fun x => le_himp_iff.mpr (mem_congr_right X Y x)

theorem prefixSubset_extensional (f V : BVSet.{0,0} C) :
    Extensional (fun m => subsetValue (prefixSet f m) V) := by
  intro m n
  exact (inf_le_inf (prefixSet_congr_length f m n) le_rfl).trans
    (subsetValue_extensional_left V _ _)

theorem basis_prefix_refinement (f V : BVSet.{0,0} C) :
    (V ∈ᴮ cylinderBasis C) ⊓ (f ∈ᴮ V) ≤
      ⨆ m : BVSet.{0,0} C,(m ∈ᴮ BVSet.omega) ⊓ subsetValue (prefixSet f m) V := by
  rw [cylinderBasis,mem_mk,iSup_inf_eq]
  apply iSup_le
  intro s
  rw [top_inf_eq]
  apply le_iSup_of_le (check (s.1 : Ordinal.{0}).toPSet)
  rw [checked_nat_mem_omega,top_inf_eq]
  have hf := mem_congr_right V (cylinderName s) f
  rw [mem_cylinderName] at hf
  have he := hf.trans (prefixSet_cylinder f s)
  apply ((le_inf he inf_le_left).trans ?_).trans (bvEq_le_subsetValue _ V)
  rw [bvEq_symm V (cylinderName s)]
  exact bvEq_trans _ _ _

theorem baireOpen_iff_basis (J : Order.Ideal C) [hJ : J.IsPrime] (U : BVSet.{0,0} C) :
    baireOpen (quotientName J U) (quotientName J (graphSpace C))
      (quotientName J BVSet.omega) ↔
    openFromBasis (quotientName J U) (quotientName J (graphSpace C))
      (quotientName J (cylinderBasis C)) := by
  constructor
  · rintro ⟨hsub,ho⟩
    refine ⟨hsub,?_⟩
    intro f hf
    obtain ⟨m,hm,hinside⟩ := ho f hf
    obtain ⟨f,rfl⟩ := quotientName_surjective J f
    obtain ⟨m,rfl⟩ := quotientName_surjective J m
    refine ⟨quotientName J (prefixSet f m),?_,?_,?_⟩
    · apply (belongs_quotientName J _ _).mpr
      have hr := accepted_meet J ((belongs_quotientName J f _).mp (hsub _ hf))
        ((belongs_quotientName J m _).mp hm)
      exact fun hn => hr (J.lower (prefixSet_in_basis f m) hn)
    · apply (prefixSet_quotient J f m f).mpr
      refine ⟨hsub _ hf,?_⟩
      exact fun _ _ _ => Iff.rfl
    · intro g hg
      obtain ⟨g,rfl⟩ := quotientName_surjective J g
      obtain ⟨hB,hp⟩ := (prefixSet_quotient J f m g).mp hg
      exact hinside _ hB hp
  · rintro ⟨hsub,ho⟩
    refine ⟨hsub,?_⟩
    intro f hf
    obtain ⟨V,hVA,hfV,hVU⟩ := ho f hf
    obtain ⟨f,rfl⟩ := quotientName_surjective J f
    obtain ⟨V,rfl⟩ := quotientName_surjective J V
    have hr := accepted_meet J ((belongs_quotientName J V _).mp hVA)
      ((belongs_quotientName J f V).mp hfV)
    have he : (⨆ m : BVSet.{0,0} C,(m ∈ᴮ BVSet.omega) ⊓
        subsetValue (prefixSet f m) V) ∉ J :=
      fun hn => hr (J.lower (basis_prefix_refinement f V) hn)
    obtain ⟨m,hm⟩ := (accepted_exists_extensional J
      (extensional_meet (extensional_mem_left BVSet.omega) (prefixSubset_extensional f V))).mp he
    obtain ⟨hm,hp⟩ := (accepted_inf J).mp hm
    refine ⟨quotientName J m,(belongs_quotientName J m _).mpr hm,?_⟩
    intro g hg hfg
    obtain ⟨g,rfl⟩ := quotientName_surjective J g
    exact hVU _ ((subsetValue_quotient J (prefixSet f m) V).mpr hp _
      ((prefixSet_quotient J f m g).mpr ⟨hg,hfg⟩))

theorem baireCompact_iff_basis (J : Order.Ideal C) [J.IsPrime] (K : BVSet.{0,0} C) :
    baireCompact (quotientName J K) (quotientName J (graphSpace C))
      (quotientName J BVSet.omega) ↔
    compactFromBasis (quotientName J K) (quotientName J (graphSpace C))
      (quotientName J (cylinderBasis C)) (quotientName J BVSet.omega) := by
  constructor
  · intro h F ho hc
    apply h F _ hc
    intro U hU
    obtain ⟨U,rfl⟩ := quotientName_surjective J U
    exact (baireOpen_iff_basis J U).mpr (ho _ hU)
  · intro h F ho hc
    apply h F _ hc
    intro U hU
    obtain ⟨U,rfl⟩ := quotientName_surjective J U
    exact (baireOpen_iff_basis J U).mp (ho _ hU)

end Michael.Forcing
