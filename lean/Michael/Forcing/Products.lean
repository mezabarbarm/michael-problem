module

public import Michael.Forcing.Injections
public import Michael.Forcing.Translate

/-! Cartesian products of arbitrary Boolean-valued sets. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

def productName (X Y : BVSet.{0,0} C) : BVSet.{0,0} C :=
  Injection.pairs (fun p : X.Index × Y.Index => X.weight p.1 ⊓ Y.weight p.2)
    (fun p => X.child p.1) (fun p => Y.child p.2)

theorem ordered_mem_product (x y X Y : BVSet.{0,0} C) :
    (ordered x y ∈ᴮ productName X Y) = (x ∈ᴮ X) ⊓ (y ∈ᴮ Y) := by
  rw [productName,Injection.pairs,mem_mk,mem_eq_iSup x X,mem_eq_iSup y Y]
  simp only [bvEq_ordered,iSup_prod,iSup_inf_eq,inf_iSup_eq]
  rw [iSup_comm (f := fun i : Y.Index => fun j : X.Index =>
    X.weight j ⊓ (x =ᴮ X.child j) ⊓ (Y.weight i ⊓ (y =ᴮ Y.child i)))]
  apply iSup_congr
  intro i
  apply iSup_congr
  intro j
  ac_rfl

theorem product_quotient (J : Order.Ideal C) [J.IsPrime] (X Y : BVSet.{0,0} C) :
    cartesian (quotientName J (productName X Y)) (quotientName J X) (quotientName J Y) := by
  intro p
  obtain ⟨p,rfl⟩ := quotientName_surjective J p
  constructor
  · intro hp
    obtain ⟨x,y,hxy⟩ := Injection.pairs_decompose
      (fun q : X.Index × Y.Index => X.weight q.1 ⊓ Y.weight q.2)
      (fun q => X.child q.1) (fun q => Y.child q.2) p
    have heq : quotientName J p = quotientName J (ordered x y) :=
      (quotientName_eq J _ _).mpr fun h =>
        ((belongs_quotientName J p (productName X Y)).mp hp) (J.lower hxy h)
    rw [heq,belongs_quotientName,ordered_mem_product,accepted_inf] at hp
    exact ⟨quotientName J x,(belongs_quotientName J x X).mpr hp.1,
      quotientName J y,(belongs_quotientName J y Y).mpr hp.2,
      heq.symm ▸ ordered_quotient J x y⟩
  · rintro ⟨x,hx,y,hy,hp⟩
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    obtain ⟨y,rfl⟩ := quotientName_surjective J y
    have heq : quotientName J p = quotientName J (ordered x y) :=
      Internal.extensionality fun z => (hp z).trans ((ordered_quotient J x y) z).symm
    rw [heq,belongs_quotientName,ordered_mem_product,accepted_inf]
    exact ⟨(belongs_quotientName J x X).mp hx,(belongs_quotientName J y Y).mp hy⟩

theorem product_family {I A : Type} (x : I → BVSet.{0,0} C) (y : A → BVSet.{0,0} C) :
    productName (BVSet.mk I x (fun _ => ⊤)) (BVSet.mk A y (fun _ => ⊤)) =
      BVSet.mk (I × A) (fun p => ordered (x p.1) (y p.2)) (fun _ => ⊤) := by
  simp only [productName,Injection.pairs,mk_index,mk_child,mk_weight,inf_top_eq]

theorem product_mem_mono {X Y D E : BVSet.{0,0} C}
    (hX : ∀ z,(z ∈ᴮ X) ≤ (z ∈ᴮ D)) (hY : ∀ z,(z ∈ᴮ Y) ≤ (z ∈ᴮ E))
    (p : BVSet.{0,0} C) : (p ∈ᴮ productName X Y) ≤ (p ∈ᴮ productName D E) := by
  rw [productName,Injection.pairs,mem_mk]
  apply iSup_le
  intro i
  have hp : X.weight i.1 ⊓ Y.weight i.2 ≤
      (ordered (X.child i.1) (Y.child i.2) ∈ᴮ productName D E) := by
    rw [ordered_mem_product]
    exact inf_le_inf ((weight_le_mem_child X i.1).trans (hX _))
      ((weight_le_mem_child Y i.2).trans (hY _))
  rw [bvEq_symm p (ordered (X.child i.1) (Y.child i.2))]
  exact (le_inf inf_le_right (inf_le_left.trans hp)).trans (mem_congr_left _ _ _)

theorem product_mem_cover {I A : Type} (X Y : BVSet.{0,0} C)
    (a : I → BVSet.{0,0} C) (b : A → BVSet.{0,0} C)
    (ha : ∀ x,(x ∈ᴮ X) ≤ ⨆ i,(x =ᴮ a i))
    (hb : ∀ y,(y ∈ᴮ Y) ≤ ⨆ j,(y =ᴮ b j)) (p : BVSet.{0,0} C) :
    (p ∈ᴮ productName X Y) ≤ ⨆ q : I × A,(p =ᴮ ordered (a q.1) (b q.2)) := by
  rw [productName,Injection.pairs,mem_mk]
  apply iSup_le
  intro q
  have h := inf_le_inf ((weight_le_mem_child X q.1).trans (ha _))
    ((weight_le_mem_child Y q.2).trans (hb _))
  apply (inf_le_inf h le_rfl).trans
  simp only [iSup_inf_eq,inf_iSup_eq]
  apply iSup_le
  intro j
  apply iSup_le
  intro i
  apply le_iSup_of_le (i,j)
  have he : ((X.child q.1 =ᴮ a i) ⊓ (Y.child q.2 =ᴮ b j)) =
      (ordered (X.child q.1) (Y.child q.2) =ᴮ ordered (a i) (b j)) :=
    (bvEq_ordered _ _ _ _).symm
  rw [he,inf_comm]
  exact bvEq_trans _ _ _

variable {D : Type} [CompleteBooleanAlgebra D]

theorem translate_pair_name (j : CompleteLatticeHom C D) (x y : BVSet.{0,0} C) :
    translate j (BVSet.pair x y) = BVSet.pair (translate j x) (translate j y) := by
  simp only [BVSet.pair,translate,map_top]
  congr 1
  funext i
  cases i with
  | up b => cases b <;> rfl

theorem translate_ordered_name (j : CompleteLatticeHom C D) (x y : BVSet.{0,0} C) :
    translate j (ordered x y) = ordered (translate j x) (translate j y) := by
  simp only [ordered,translate_pair_name]

theorem translate_product (j : CompleteLatticeHom C D) (X Y : BVSet.{0,0} C) :
    translate j (productName X Y) = productName (translate j X) (translate j Y) := by
  cases X with
  | mk I a w =>
    cases Y with
    | mk A b v =>
      simp only [productName,Injection.pairs,translate,mk_index,mk_child,mk_weight,
        map_inf,translate_ordered_name]

end Michael.Forcing
