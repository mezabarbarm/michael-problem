module

public import Michael.Forcing.GroundFilterFinite
public import Michael.Forcing.GroundWidth
public import Michael.Ultra.GroundLengths

/-!
# Cluster points in internally finite alphabets

The coordinate alphabets may be arbitrary sets. An ultrafilter on
the indices selects one digit per coordinate. Finite intersections
then ensure agreement on simultaneous prefixes arbitrarily late.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSequenceDigit (Y k i a : M) : Prop :=
  ∃ z, graphAt Y k z ∧ graphAt z i a

def groundSequenceDigitF (Y k i a : Fin n) : Code n :=
  exQ (graphAtF Y.castSucc k.castSucc (Fin.last n) ⊓ graphAtF (Fin.last n) i.castSucc a.castSucc)

theorem realize_groundSequenceDigit (Y k i a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSequenceDigitF Y k i a).Realize env vec ↔ groundSequenceDigit (vec Y) (vec k) (vec i)
      (vec a) := by
  simp only [groundSequenceDigitF, groundSequenceDigit, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundClusterDigit (Y U i a : M) : Prop :=
  ∃ D, belongs D U ∧ ∀ k, belongs k D → groundSequenceDigit Y k i a

def groundClusterDigitF (Y U i a : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) U.castSucc ⊓ allQ (impQ (belongsF (Fin.last (n+1)) (Fin.last
    n).castSucc) (groundSequenceDigitF Y.castSucc.castSucc (Fin.last (n+1)) i.castSucc.castSucc
    a.castSucc.castSucc)))

theorem realize_groundClusterDigit (Y U i a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundClusterDigitF Y U i a).Realize env vec ↔ groundClusterDigit (vec Y) (vec U) (vec i)
      (vec a) := by
  simp only [groundClusterDigitF, groundClusterDigit, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_groundSequenceDigit, Fin.snoc_last, Fin.snoc_castSucc]

def groundCluster (w Y y : M) : Prop :=
  ∀ m, belongs m w → ∃ k z, graphAt Y k z ∧ belongs m k ∧ samePrefix y z m

def groundClusterF (w Y y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (exQ (exQ (graphAtF (l3 Y) (Fin.last
    (n+1)).castSucc (Fin.last (n+2)) ⊓ (belongsF (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc ⊓ samePrefixF (l3 y) (Fin.last (n+2)) (Fin.last n).castSucc.castSucc)))))

theorem realize_groundCluster (w Y y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundClusterF w Y y).Realize env vec ↔ groundCluster (vec w) (vec Y) (vec y) := by
  simp only [groundClusterF, groundCluster, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_graphAt, realize_samePrefix, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w Ω B U L Y i a b k A y : M}

theorem groundSequenceDigit.unique (hy : functionOn Y Ω)
    (hf : ∀ k z, graphAt Y k z → functionGraph z w B)
    (ha : groundSequenceDigit Y k i a) (hb : groundSequenceDigit Y k i b) : a = b := by
  obtain ⟨z,hz,ha⟩ := ha
  obtain ⟨z',hz',hb⟩ := hb
  obtain rfl := hy.single hz hz'
  exact (show functionOn z w from ⟨B,hf _ _ hz⟩).single ha hb

theorem ultrafilterOn.cluster_digit (hu : ultrafilterOn Ω U) (hw : omegaSet w)
    (hy : functionOn Y Ω) (hf : ∀ k z, graphAt Y k z → functionGraph z w B)
    (hi : belongs i w) (ha : groundFinite A w)
    (he : ∀ k a, groundSequenceDigit Y k i a → belongs a A) :
    ∃ b, belongs b B ∧ groundClusterDigit Y U i b := by
  obtain ⟨f,hf',hg⟩ := ground_definable_function Ω A (groundSequenceDigitF 0 2 1 3)
    ![Y,i] (fun k a => groundSequenceDigit Y k i a)
    (fun _ _ => realize_groundSequenceDigit _ _ _ _ _ _) (fun k hk => by
      obtain ⟨z,hz,_⟩ := hy.entry hk
      obtain ⟨b,_,hb,_⟩ := (hf k z hz).2 i hi
      exact ⟨b,⟨z,hz,hb⟩,fun _ h => h.unique hy hf ⟨z,hz,hb⟩⟩)
    (fun k _ a h => he k a h)
  obtain ⟨b,_,D,hd,hD⟩ := hu.finite_fiber hw ha hf'
  have hb (k : M) (hk : belongs k D) : groundSequenceDigit Y k i b :=
    (hg k ((hD _).mp hk).1 b).mp ((hD _).mp hk).2
  obtain ⟨k,hk⟩ := hu.nonempty hd
  obtain ⟨z,hz,hb'⟩ := hb k hk
  exact ⟨b,(hf k z hz).value hi hb',D,hd,hb⟩

theorem ultrafilterOn.cluster_prefix (hu : ultrafilterOn Ω U) (hw : omegaSet w)
    (hy : functionOn Y Ω) (hf : ∀ k z, graphAt Y k z → functionGraph z w B)
    (hy' : functionGraph y w B) (hchosen : ∀ i a, graphAt y i a → groundClusterDigit Y U i a)
    {m : M} (hm : belongs m w) :
    ∃ D, belongs D U ∧ ∀ k, belongs k D → ∀ z, graphAt Y k z → samePrefix y z m := by
  let φ : Code 5 := belongsF 4 0 ⊓ exQ (graphAtF 1 3 5 ⊓ allQ
    (impQ (belongsF 6 4) (groundSequenceDigitF 2 6 3 5)))
  have eq (i D : M) : φ.Realize default (Fin.snoc (Fin.snoc ![U,y,Y] i) D) ↔
      belongs D U ∧ ∃ a, graphAt y i a ∧ ∀ k, belongs k D → groundSequenceDigit Y k i a := by
    simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
      realize_graphAt,realize_groundSequenceDigit]
    rfl
  obtain ⟨G,hG,he⟩ := ground_uniformize m φ ![U,y,Y] (by
    intro i hi
    obtain ⟨a,_,ha,_⟩ := hy'.2 i (hw.transitive _ hm _ hi)
    obtain ⟨D,hd,hD⟩ := hchosen _ _ ha
    exact ⟨D,(eq i D).mpr ⟨hd,a,ha,hD⟩⟩)
  simp only [eq] at he
  obtain ⟨T,ht,_⟩ := hG.range
  have htu : isSubset T U := by
    intro D hd
    obtain ⟨i,hi⟩ := (ht _).mp hd
    exact (he i D hi).1
  obtain ⟨D,hd,hD⟩ := hu.finite_intersection hw
    ((groundFinite.omega_member hm).image (hG.onto ht)) htu
  refine ⟨D,hd,?_⟩
  intro k hk z hz i hi b
  obtain ⟨E,hE,_⟩ := hG.entry hi
  obtain ⟨_,a,ha,he'⟩ := he _ _ hE
  obtain ⟨z',hz',hza⟩ := he' k (((hD _).mp hk).2 _ ((ht _).mpr ⟨i,hE⟩))
  obtain rfl := hy.single hz hz'
  have hiw := hw.transitive _ hm _ hi
  exact ⟨fun hb => hy'.single hiw ha hb ▸ hza,fun hb => (hf _ _ hz).single hiw hza hb ▸ ha⟩

theorem ground_cluster (hw : omegaSet w) (hy : functionOn Y w)
    (hf : ∀ k z, graphAt Y k z → functionGraph z w B)
    (he : ∀ i, belongs i w → ∃ A, groundFinite A w ∧
      ∀ k a, groundSequenceDigit Y k i a → belongs a A) :
    ∃ y, functionGraph y w B ∧ groundCluster w Y y := by
  obtain ⟨L,hL,hid⟩ := ground_definable_function w w (sameF 0 1) (default : Fin 0 → M)
    Eq (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ he => he.symm⟩)
    (fun _ hx _ he => he ▸ hx)
  obtain ⟨U,⟨hu,_⟩,hl⟩ := ground_long_ultrafilter hw hL (by
    intro i hi
    obtain ⟨j,hj,hs⟩ := hw.1.2 i hi
    exact ⟨j,hj,j,(hid j hj j).mpr rfl,(hs i).mpr (.inr rfl)⟩)
  obtain ⟨y,hy',hc⟩ := ground_uniformize w
    (belongsF 4 0 ⊓ groundClusterDigitF 1 2 3 4) ![B,Y,U] (by
      intro i hi
      obtain ⟨A,ha,he⟩ := he i hi
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundClusterDigit]
      exact hu.cluster_digit hw hy hf hi ha he)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundClusterDigit] at hc
  have hfy := hy'.bounded_by (fun i a h => (hc i a h).1)
  refine ⟨y,hfy,?_⟩
  intro m hm
  obtain ⟨D,hd,hD⟩ := hu.cluster_prefix hw hy hf hfy (fun i a h => (hc i a h).2) hm
  obtain ⟨E,hE,hE'⟩ := hl m hm
  obtain ⟨T,hT,hT'⟩ := hu.intersection D E hd hE
  obtain ⟨k,hk⟩ := hu.nonempty hT
  obtain ⟨hkd,hke⟩ := (hT' _).mp hk
  obtain ⟨hkw,j,hkj,hmj⟩ := (hE' _).mp hke
  obtain rfl := (hid k hkw j).mp hkj
  obtain ⟨z,hz,_⟩ := hy.entry hkw
  exact ⟨k,z,hz,hmj,hD k hkd z hz⟩

end Michael.Internal
