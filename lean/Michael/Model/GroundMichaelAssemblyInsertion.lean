module

public import Michael.Model.GroundMichaelAssembly
public import Michael.First.GroundInsertionDense
public import Michael.Forcing.GroundRealAbsolute

/-! # Which part of the rank must have been read in the prefix?

It suffices to have, separately for each threshold, a prefix set of the
high monotone reals. No sequence of such sets or of gap witnesses needs to
be present there. The second lemma produces those sets from any relation
whose ordinal entries agree with the final rank on the prefix reals.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b L w κ : M} {G : Set M}
  {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {π : GroundProjection L P R Q S} {hs : forcingOrder Q S b}
  {E T ρ a i : hg.Extension ho.preorder}
  {d : (hg.project ho.preorder π).Extension hs.preorder}

def groundHighTrace (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (π : GroundProjection L P R Q S) (hs : forcingOrder Q S b)
    (w : M) (ρ i : hg.Extension ho.preorder) : Prop :=
  let hq := hg.project ho.preorder π
  ∃ Z : hq.Extension hs.preorder, ∀ z x, GroundRealTrace hq hs hg ho w z x →
    (belongs z Z ↔ groundUltraMono x ∧ ∃ β, graphAt ρ x β ∧ isSubset i β)

theorem groundHighTrace.of_relation
    {B : hg.Extension ho.preorder}
    {r : (hg.project ho.preorder π).Extension hs.preorder}
    (hB : baireSpace B (hg.embed ho w)) (hr : functionGraph ρ B (hg.embed ho κ))
    (hread : ∀ z x, GroundRealTrace (hg.project ho.preorder π) hs hg ho w z x →
      ∀ α, belongs α κ →
        (graphAt r z ((hg.project ho.preorder π).embed hs α) ↔ graphAt ρ x (hg.embed ho α)))
    (j : M) : groundHighTrace hg ho π hs w ρ (hg.embed ho j) := by
  let hq := hg.project ho.preorder π
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  obtain ⟨C,hC,_⟩ := ground_functions (hq.embed hs w) (hq.embed hs w)
  let φ : Code 4 := groundUltraMonoF 3 ⊓ exQ
    (belongsF 4 1 ⊓ (graphAtF 0 3 4 ⊓ isSubsetF 2 4))
  obtain ⟨Z,hZ⟩ := ground_separate C φ ![r,hq.embed hs κ,hq.embed hs j]
  have eq (z : hq.Extension hs.preorder) : belongs z Z ↔
      belongs z C ∧ groundUltraMono z ∧ ∃ β, belongs β (hq.embed hs κ) ∧
        graphAt r z β ∧ isSubset (hq.embed hs j) β := by
    simp only [hZ,φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_groundUltraMono,realize_belongs,realize_graphAt,realize_isSubset]
    rfl
  refine ⟨Z,?_⟩
  intro z x hx
  rw [eq]
  constructor
  · rintro ⟨_,hm,β,hβ,hzβ,hjβ⟩
    obtain ⟨α,hα,rfl⟩ := (hq.belongs_embed_iff hs β κ).mp hβ
    exact ⟨hx.mono hm,hg.embed ho α,(hread z x hx α hα).mp hzβ,
      (hg.embed_subset ho j α).mpr ((hq.embed_subset hs j α).mp hjβ)⟩
  · rintro ⟨hm,β,hxβ,hjβ⟩
    obtain ⟨α,hα,rfl⟩ := (hg.belongs_embed_iff ho β κ).mp
      (hr.value ((hB x).mpr hx.2.1) hxβ)
    exact ⟨(hC z).mpr hx.1,hx.symm.mono hm,hq.embed hs α,(hq.embed_mem hs α κ).mpr hα,
      (hread z x hx α hα).mpr hxβ,(hq.embed_subset hs j α).mpr
        ((hg.embed_subset ho j α).mp hjβ)⟩

/-- Use the insertion theorem *in the prefix* on the high section. This
step uses only the old section, not a full old graph of the rank. -/
theorem groundHighTrace.insert (hhigh : groundHighTrace hg ho π hs w ρ i)
    (ha : GroundRealTrace (hg.project ho.preorder π) hs hg ho w d a)
    (hE : ∀ x, belongs x E ↔ ∃ z, GroundRealTrace (hg.project ho.preorder π) hs hg ho w z x)
    (hins : ∀ Z, groundInsertionFamily ((hg.project ho.preorder π).embed hs w) d Z →
      ∃ z, belongs z Z ∧ ∃ x, GroundRealTrace (hg.project ho.preorder π) hs hg ho w z x ∧
        ∃ y, belongs y T ∧ groundEventuallyLE x y (hg.embed ho w))
    (hgap : ∀ q, belongs q E → groundBairePlus (hg.embed ho w) q →
      ∃ x, belongs x E ∧ groundGapHigh ρ (hg.embed ho w) a i q x) :
    ∃ x, belongs x E ∧ ∃ y, belongs y T ∧ groundEventuallyLE x y (hg.embed ho w) ∧
      ∃ α, graphAt ρ x α ∧ isSubset i α := by
  obtain ⟨Z,hZ⟩ := hhigh
  obtain ⟨z,hz,x,hx,y,hy,hxy⟩ := hins Z (by
    intro p hp
    obtain ⟨q,hq,_⟩ := π.lift_real ho hs hg hp.1
    obtain ⟨x,hx,hu,hg',hβ⟩ := hgap q ((hE q).mpr ⟨p,hq⟩) (hq.bairePlus ⟨hp.1,hp.2.2⟩)
    obtain ⟨z,hz⟩ := (hE x).mp hx
    exact ⟨z,(hZ z x hz).mpr ⟨hu,hβ⟩,hz.1,hz.symm.mono hu,(hz.gap_iff ha hq).mpr hg'⟩)
  exact ⟨x,(hE x).mpr ⟨z,hx⟩,y,hy,hxy,((hZ z x hx).mp hz).2⟩

end Michael.Internal
