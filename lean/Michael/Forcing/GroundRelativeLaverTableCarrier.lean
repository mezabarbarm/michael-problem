module

public import Michael.Forcing.GroundRelativeLaverTableHull
public import Michael.Forcing.GroundBitNames
public import Michael.Forcing.GroundFunctions

/-! # An internal carrier for all normalized slalom tests

Fix the ground alphabet B. A clipped slalom is a graph contained
in the checked image of X = ω × P(B) computed in the ground. Its
bit name is a subset of check '' X × P, with P the forcing set.
The whole carrier I is fixed in the ground before a generic is chosen.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}


variable {B C D J' V L : M}

def groundLaverCarrier (P t w B C X I : M) : Prop :=
  powerSet C B ∧ groundProduct X w C ∧
    ∀ x f g E Y V, groundWidth w f → groundWidth w g → groundLabelAlphabet w B E →
      groundBitName P t X V Y → groundLaverIndex x f g E Y → belongs x I

variable [M ⊨ ZFC.theory]

/-- No assumption of chain condition, properness or external countability. -/
theorem forcingOrder.bit_name_bound (ho : forcingOrder P R t) (X : M) :
    ∃ L, ∀ V Y, groundBitName P t X V Y → belongs Y L := by
  obtain ⟨J,F,hF,he⟩ := ground_function X (checkedNameF 0 1 2 3) ![P,t] (by
    intro i _
    simp only [realize_checkedName]
    exact checkedName_existsUnique ho.2.2.2.1 i)
  simp only [realize_checkedName] at he
  obtain ⟨D,hD,_⟩ := ground_product J P
  obtain ⟨L,hL⟩ := ground_powerset D
  refine ⟨L,?_⟩
  intro V Y h
  apply (hL Y).mpr
  intro z hz
  obtain ⟨y,_,p,hp,hz'⟩ := h.1.entry hz
  obtain ⟨i,A,hi,hiy,_,_⟩ := (h.2 y p).mp ⟨z,hz,hz'⟩
  exact (hD z).mpr ⟨y,hF.1.value hi ((he i hi y).mpr hiy),p,hp,hz'⟩

theorem forcingOrder.laver_carrier (ho : forcingOrder P R t) (w B : M) :
    ∃ C X I, groundLaverCarrier P t w B C X I := by
  obtain ⟨C,hC⟩ := ground_powerset B
  obtain ⟨X,hX,_⟩ := ground_product w C
  obtain ⟨L,hL⟩ := ho.bit_name_bound X
  obtain ⟨F,hF,_⟩ := ground_functions w w
  obtain ⟨D,hD,_⟩ := ground_functions w C
  obtain ⟨K,hK,_⟩ := ground_product F F
  obtain ⟨Q,hQ,_⟩ := ground_product D L
  obtain ⟨I,hI,_⟩ := ground_product K Q
  refine ⟨C,X,I,hC,hX,?_⟩
  rintro x f g E Y V hf hg hE hn ⟨a,b,hx,ha,hb⟩
  have he := hE.1.bounded_by (B := C) (fun i y hy => (hC y).mpr (hE.2 i y hy).1)
  exact (hI x).mpr ⟨a,(hK a).mpr ⟨f,(hF f).mpr hf.1,g,(hF g).mpr hg.1,ha⟩,
    b,(hQ b).mpr ⟨E,(hD E).mpr he,Y,hL V Y hn,hb⟩,hx⟩

/-- Any subset of a checked set has an interpretation by a bit name.
This is a statement about an individual generic extension. -/
theorem GroundGeneric.subset_bit_name {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) {Y : hg.Extension ho.preorder}
    (hs : isSubset Y (hg.embed ho X)) :
    ∃ V, groundBits P R X V ∧ ∃ N : GroundName P,
      groundBitName P t X V N.val ∧ hg.interpret ho.preorder N = Y := by
  let _ := hg.zfc ho
  obtain ⟨V,hv,hr⟩ := hg.bits_of_subset ho hs
  obtain ⟨y,hn⟩ := ground_bits_name ho hv
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  have he := hn.read_bits hv ho hg hJ
  exact ⟨V,hv,⟨y,hn.1⟩,hn,extensionality fun u => (he u).trans (hr J hJ u).symm⟩

end Michael.Internal
