module

public import Michael.Combinatorics.LaverRelative

/-! Finite alphabets and finite products of Boolean partitions. -/

@[expose] public section

open Set

namespace Michael

variable {C : Type*} [CompleteBooleanAlgebra C] {X Y : Type*}

noncomputable def familyMap (f : X → Y) (v : X → C) (y : Y) : C :=
  ⨆ x, ⨆ _ : f x = y, v x

theorem familyMap_total (f : X → Y) (v : X → C) :
    (⨆ y, familyMap f v y) = ⨆ x, v x := by
  unfold familyMap
  apply le_antisymm
  · exact iSup_le fun y => iSup_le fun x => iSup_le fun _ => le_iSup v x
  · exact iSup_le fun x => le_iSup_of_le (f x) (le_iSup_of_le x (le_iSup_of_le rfl le_rfl))

theorem familyMap_equiv (e : X ≃ Y) (v : X → C) (y : Y) :
    familyMap e v y = v (e.symm y) := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun h => ?_
    rw [← h,e.symm_apply_apply]
  · exact le_iSup_of_le (e.symm y) (le_iSup_of_le (e.apply_symm_apply y) le_rfl)

theorem familyMap_mono (f : X → Y) {v w : X → C} (h : ∀ x, v x ≤ w x) :
    ∀ y, familyMap f v y ≤ familyMap f w y := by
  intro y
  exact iSup_mono fun x => iSup_mono fun _ => h x

theorem map_familyMap {D : Type*} [CompleteBooleanAlgebra D]
    (j : CompleteLatticeHom C D) (f : X → Y) (v : X → C) (y : Y) :
    j (familyMap f v y) = familyMap f (fun x => j (v x)) y := by
  simp only [familyMap,map_iSup]

theorem Partition.map {v : X → C} (h : Partition v) (f : X → Y) :
    Partition (familyMap f v) := by
  refine ⟨(familyMap_total f v).trans h.1,?_⟩
  intro x y hxy
  unfold familyMap
  simp only [iSup_inf_eq,inf_iSup_eq]
  apply bot_unique
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hb => ?_
  have hab : a ≠ b := by rintro rfl; exact hxy (hb.symm.trans ha)
  exact (h.2 b a (Ne.symm hab)).le

noncomputable def finiteBound (v : X → C) (F : Finset X) : C :=
  ⨅ x, ⨅ _ : x ∉ F, (v x)ᶜ

theorem finiteBound_le {v : X → C} {F : Finset X} {x : X} (hx : x ∉ F) :
    finiteBound v F ≤ (v x)ᶜ :=
  (iInf_le _ x).trans (iInf_le _ hx)

theorem LocallyFiniteAlphabet.map {v : X → C} (h : LocallyFiniteAlphabet v) (f : X → Y) :
    LocallyFiniteAlphabet (familyMap f v) := by
  classical
  refine ⟨(familyMap_total f v).trans h.1,top_unique ?_⟩
  rw [← h.2]
  refine iSup_le fun F => le_iSup_of_le (F.image f) ?_
  refine le_iInf fun y => le_iInf fun hy => ?_
  rw [familyMap,compl_iSup]
  refine le_iInf fun x => ?_
  rw [compl_iSup]
  refine le_iInf fun hxy => finiteBound_le ?_
  intro hx
  exact hy (hxy ▸ Finset.mem_image_of_mem f hx)

def familyProd (v : X → C) (w : Y → C) (p : X × Y) : C := v p.1 ⊓ w p.2

theorem familyProd_total (v : X → C) (w : Y → C) :
    (⨆ p, familyProd v w p) = (⨆ x, v x) ⊓ ⨆ y, w y := by
  simp only [familyProd,iSup_prod,iSup_inf_eq,inf_iSup_eq]
  exact iSup_comm

theorem Partition.prod {v : X → C} {w : Y → C} (hv : Partition v) (hw : Partition w) :
    Partition (familyProd v w) := by
  refine ⟨by rw [familyProd_total,hv.1,hw.1,inf_top_eq],?_⟩
  intro p q hpq
  apply bot_unique
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun he => hpq (Prod.ext h he)
    exact (inf_le_inf inf_le_right inf_le_right).trans (hw.2 _ _ h').le
  · exact (inf_le_inf inf_le_left inf_le_left).trans (hv.2 _ _ h).le

theorem finiteBound_prod (v : X → C) (w : Y → C) (F : Finset X) (G : Finset Y) :
    finiteBound v F ⊓ finiteBound w G ≤ finiteBound (familyProd v w) (F ×ˢ G) := by
  classical
  refine le_iInf fun p => le_iInf fun hp => ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_cases hx : p.1 ∈ F
  · have hy : p.2 ∉ G := fun hy => hp (Finset.mem_product.mpr ⟨hx,hy⟩)
    apply bot_unique
    exact (inf_le_inf (inf_le_right.trans (finiteBound_le hy)) inf_le_right).trans_eq
      compl_inf_eq_bot
  · apply bot_unique
    exact (inf_le_inf (inf_le_left.trans (finiteBound_le hx)) inf_le_left).trans_eq
      compl_inf_eq_bot

theorem LocallyFiniteAlphabet.prod {v : X → C} {w : Y → C}
    (hv : LocallyFiniteAlphabet v) (hw : LocallyFiniteAlphabet w) :
    LocallyFiniteAlphabet (familyProd v w) := by
  refine ⟨by rw [familyProd_total,hv.1,hw.1,inf_top_eq],top_unique ?_⟩
  have h : (⨆ F, finiteBound v F) ⊓ (⨆ G, finiteBound w G) = ⊤ := by
    rw [show (⨆ F,finiteBound v F)=⊤ from hv.2,
      show (⨆ G,finiteBound w G)=⊤ from hw.2,inf_top_eq]
  rw [← h,iSup_inf_eq]
  refine iSup_le fun F => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun G => le_iSup_of_le (F ×ˢ G) (finiteBound_prod v w F G)

theorem LocallyFiniteAlphabet.of_finite [Finite X] {v : X → C}
    (h : (⨆ x,v x)=⊤) : LocallyFiniteAlphabet v := by
  classical
  let _ := Fintype.ofFinite X
  refine ⟨h,top_unique (le_iSup_of_le Finset.univ ?_)⟩
  simp

def tupleFamily (v : ℕ → X → C) (n : ℕ) (f : Fin n → X) : C :=
  ⨅ i : Fin n, v i.val (f i)

theorem tupleFamily_zero (v : ℕ → X → C) (f : Fin 0 → X) : tupleFamily v 0 f = ⊤ := by
  simp [tupleFamily]

theorem tupleFamily_succ (v : ℕ → X → C) (n : ℕ) :
    tupleFamily v (n+1) = familyMap (Fin.consEquiv (fun _ : Fin (n+1) => X))
      (familyProd (v 0) (tupleFamily (fun i => v (i+1)) n)) := by
  funext f
  rw [familyMap_equiv]
  change (⨅ i : Fin (n+1), v i.val (f i)) =
    v 0 (f 0) ⊓ (⨅ i : Fin n, v (i.val+1) (f i.succ))
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun i => iInf_le _ i.succ)
  · apply le_iInf
    intro i
    refine Fin.cases inf_le_left (fun j => ?_) i
    exact inf_le_right.trans (iInf_le _ j)

theorem Partition.tuple {v : ℕ → X → C} (h : ∀ i, Partition (v i)) (n : ℕ) :
    Partition (tupleFamily v n) := by
  induction n generalizing v with
  | zero =>
    constructor
    · simp [tupleFamily]
    · intro f g hfg
      exact (hfg (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [tupleFamily_succ]
    exact ((h 0).prod (ih (fun i => h (i+1)))).map _

theorem LocallyFiniteAlphabet.tuple {v : ℕ → X → C}
    (h : ∀ i, LocallyFiniteAlphabet (v i)) (n : ℕ) :
    LocallyFiniteAlphabet (tupleFamily v n) := by
  induction n generalizing v with
  | zero =>
    apply LocallyFiniteAlphabet.of_finite
    simp [tupleFamily]
  | succ n ih =>
    rw [tupleFamily_succ]
    exact ((h 0).prod (ih (fun i => h (i+1)))).map _

abbrev FiniteWord (X : Type*) := Σ n : ℕ, Fin n → X

noncomputable def prefixFamily (v : ℕ → X → C) (n : ℕ) : FiniteWord X → C :=
  familyMap (Sigma.mk n) (tupleFamily v n)

theorem Partition.prefix {v : ℕ → X → C} (h : ∀ i, Partition (v i)) (n : ℕ) :
    Partition (prefixFamily v n) := (Partition.tuple h n).map _

theorem LocallyFiniteAlphabet.prefix {v : ℕ → X → C}
    (h : ∀ i, LocallyFiniteAlphabet (v i)) (n : ℕ) :
    LocallyFiniteAlphabet (prefixFamily v n) := (LocallyFiniteAlphabet.tuple h n).map _

theorem RelativeLaver.identity (C : Type) [CompleteBooleanAlgebra C] :
    RelativeLaver (CompleteLatticeHom.id C) := by
  classical
  intro X _ E _ y hy _ p hp
  let z : ℕ → Finset X → C := fun i => familyMap (fun x : X => ({x} : Finset X)) (y i)
  refine ⟨p,hp,le_rfl,z,fun i => (hy i).map _,?_,?_⟩
  · intro i F hF
    by_contra hc
    apply hF
    apply bot_unique
    refine iSup_le fun x => iSup_le fun hx => ?_
    subst F
    simp at hc
  · intro i F
    change p ⊓ familyMap (fun x : X => ({x} : Finset X)) (y i) F ≤ _
    unfold familyMap
    simp only [inf_iSup_eq]
    refine iSup_le fun x => iSup_le fun hx => ?_
    exact le_iSup_of_le (⟨x,hx ▸ Finset.mem_singleton_self x⟩ : ↥F) inf_le_right

end Michael
