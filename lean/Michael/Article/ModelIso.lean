module
public import Michael.Article.Elementary

/-! # Restriction of a structure isomorphism to the named sorts -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Set Order Michael.Forcing Michael.Iteration
open scoped Classical
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
noncomputable section
namespace Michael.Article.Twins.Models
variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S}
  {A : Labels R OmegaOne}

open Object
variable {M N : Model A} (σ : M ≃[lang] N)

theorem congr_rel {n : ℕ} (r : Relation n) (v : Fin n → M) :
    relate (A := A) r (fun i => (σ (v i)).val) ↔ relate (A := A) r (fun i => (v i).val) :=
  σ.map_rel' r v

abbrev part (M : Model A) {X : Type} (g : X → Object A) := {x : X | g x ∈ M}

theorem part_equiv {X : Type} (g : X → Object A) (e : Function.Injective g) (r : Relation 1)
    (hr : ∀ u : Object A, relate r (fun _ => u) ↔ ∃ x, g x = u) :
    ∃ f : part M g ≃ part N g, ∀ x, (σ ⟨g x.val,x.property⟩).val = g (f x).val := by
  have ex (x : part M g) : ∃ y : part N g, (σ ⟨g x.val,x.property⟩).val = g y.val := by
    let t : M := ⟨g x.val,x.property⟩
    have h := (congr_rel σ r (fun _ => t)).mpr ((hr _).mpr ⟨x.val,rfl⟩)
    obtain ⟨y,hy⟩ := (hr _).mp h
    have hmem : g y ∈ N := hy.symm ▸ (σ t).property
    exact ⟨⟨y,hmem⟩,hy.symm⟩
  choose f hf using ex
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (e (congrArg Subtype.val (σ.injective (Subtype.ext
      ((hf x).trans ((congrArg (fun z => g z.val) h).trans (hf y).symm))))))
  have hs : Function.Surjective f := by
    intro y
    let t : N := ⟨g y.val,y.property⟩
    have h := (congr_rel σ.symm r (fun _ => t)).mpr ((hr _).mpr ⟨y.val,rfl⟩)
    obtain ⟨x,hx⟩ := (hr _).mp h
    have hmem : g x ∈ M := hx.symm ▸ (σ.symm t).property
    let z : part M g := ⟨x,hmem⟩
    have he : (⟨g z.val,z.property⟩ : M) = σ.symm t := Subtype.ext hx
    refine ⟨z,Subtype.ext (e ?_)⟩
    rw [← hf,he,σ.apply_symm_apply]
  exact ⟨_root_.Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

theorem restrict_iso (hM : (M : Set (Object A)).Countable) (hN : (N : Set (Object A)).Countable) :
    ∃ f : Iso (trace M hM) (trace N hN),
      (∀ i : (trace M hM).indices, (σ ⟨idx i.val,i.property⟩).val = idx (f.index i).val) ∧
      (∀ p : (trace M hM).poset, (σ ⟨condition p.val,p.property⟩).val = condition (f.cond p).val) := by
  obtain ⟨i,hi⟩ := part_equiv σ idx (fun _ _ h => Object.idx.inj h) .isIndex (fun _ => Iff.rfl)
  obtain ⟨c,hc⟩ := part_equiv σ labelObj (fun _ _ h => Object.labelObj.inj h) .isCode (fun _ => Iff.rfl)
  obtain ⟨p,hp⟩ := part_equiv σ condition (fun _ _ h => Object.condition.inj h)
    .isCondition (fun _ => Iff.rfl)
  have hio (x y : part M idx) : i x ≤ i y ↔ x ≤ y := by
    have h := congr_rel σ .indexLE ![⟨idx x.val,x.property⟩,⟨idx y.val,y.property⟩]
    change relate (A := A) .indexLE ![(σ ⟨idx x.val,x.property⟩).val,(σ ⟨idx y.val,y.property⟩).val] ↔ _ at h
    rw [hi x,hi y] at h
    exact h
  have hco (x y : part M labelObj) : c x ≤ c y ↔ x ≤ y := by
    have h := congr_rel σ .codeLE ![⟨labelObj x.val,x.property⟩,⟨labelObj y.val,y.property⟩]
    change relate (A := A) .codeLE ![(σ ⟨labelObj x.val,x.property⟩).val,(σ ⟨labelObj y.val,y.property⟩).val] ↔ _ at h
    rw [hc x,hc y] at h
    exact h
  refine ⟨⟨⟨i,hio _ _⟩,⟨c,hco _ _⟩,p,?_,?_⟩,hi,hp⟩
  · intro y x
    have h := congr_rel σ .support ![⟨idx x.val,x.property⟩,⟨condition y.val,y.property⟩]
    change relate (A := A) .support ![(σ ⟨idx x.val,x.property⟩).val,
      (σ ⟨condition y.val,y.property⟩).val] ↔ _ at h
    rw [hi x,hp y] at h
    exact h.symm
  · intro x y z b
    have h := congr_rel σ .decides ![⟨idx x.val,x.property⟩,⟨condition y.val,y.property⟩,
      ⟨condition z.val,z.property⟩,⟨labelObj b.val,b.property⟩]
    change relate (A := A) .decides ![(σ ⟨idx x.val,x.property⟩).val,
      (σ ⟨condition y.val,y.property⟩).val,(σ ⟨condition z.val,z.property⟩).val,
      (σ ⟨labelObj b.val,b.property⟩).val] ↔ _ at h
    rw [hi x,hp y,hp z,hc b] at h
    exact h.mpr

end Michael.Article.Twins.Models
end
