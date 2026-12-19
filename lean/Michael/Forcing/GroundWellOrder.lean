module

public import Michael.Forcing.GroundChoice

/-!
# Well-ordering a set inside an arbitrary model of ZFC

For subsets A of U, a ground selector gives a successor A⁺ by adding
a single element of U outside A whenever possible. Take the smallest
family closed under successors and internal unions. For every A in the
family, any other member is contained in A or contains A⁺.

The strict order x < y is witnessed by a member of the family containing
x and omitting y. The union of all members missing a given nonempty set
has a successor adding exactly the least element of that set.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Strict well-order, with least elements for all nonempty internal subsets. -/
def groundWellOrder (U R : M) : Prop :=
  (∀ x y, graphAt R x y → belongs x U ∧ belongs y U) ∧
    (∀ x, ¬graphAt R x x) ∧
    (∀ x y z, graphAt R x y → graphAt R y z → graphAt R x z) ∧
    ∀ S, isSubset S U → (∃ x, belongs x S) →
      ∃ x, belongs x S ∧ ∀ y, belongs y S → y ≠ x → graphAt R x y

private def addOne (U c A B : M) : Prop :=
  ∀ x, belongs x B ↔ belongs x U ∧ (belongs x A ∨
    ∃ S, (∀ y, belongs y S ↔ belongs y U ∧ ¬ belongs y A) ∧ graphAt c S x)

private def addOneF : Code 4 :=
  allQ (iffQ (belongsF 4 3) (belongsF 4 0 ⊓ (belongsF 4 2 ⊔
    exQ (allQ (iffQ (belongsF 6 5) (belongsF 6 0 ⊓ notQ (belongsF 6 2))) ⊓
      graphAtF 1 5 4))))

private theorem realize_addOne (U c A B : M) :
    addOneF.Realize default (Fin.snoc (Fin.snoc ![U,c] A) B) ↔ addOne U c A B := by
  simp only [addOneF, addOne, allQ, exQ, iffQ, notQ, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_not,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_belongs, realize_graphAt]
  rfl

private def growth (U T : M) : Prop :=
  ∀ A, isSubset A U → ∃ B, graphAt T A B ∧ (∀ B', graphAt T A B' → B' = B) ∧
    isSubset A B ∧ isSubset B U ∧
    (¬isSubset U A → ∃ x, belongs x B ∧ ¬belongs x A ∧
      ∀ y, belongs y B → ¬belongs y A → y = x)

def groundClosedFamily (T C : M) : Prop :=
  (∀ A, belongs A C → ∀ B, graphAt T A B → belongs B C) ∧
  (∀ F, isSubset F C → ∀ B, unionSet B F → belongs B C)

private def groundClosedFamilyF (T C : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) C.castSucc)
    (allQ (impQ (graphAtF T.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (belongsF (Fin.last (n+1)) C.castSucc.castSucc)))) ⊓
  allQ (impQ (isSubsetF (Fin.last n) C.castSucc)
    (allQ (impQ (unionSetF (Fin.last (n+1)) (Fin.last n).castSucc)
      (belongsF (Fin.last (n+1)) C.castSucc.castSucc))))

private theorem realize_groundClosedFamily (T C : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundClosedFamilyF T C).Realize a v ↔ groundClosedFamily (v T) (v C) := by
  simp only [groundClosedFamilyF, groundClosedFamily, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_graphAt, realize_belongs,
    realize_isSubset, realize_unionSet, Fin.snoc_last, Fin.snoc_castSucc]

structure leastGroundFamily (U T C : M) : Prop where
  domain : ∀ A, belongs A C → isSubset A U
  closed : groundClosedFamily T C
  least : ∀ D, groundClosedFamily T D → isSubset C D

variable [M ⊨ ZFC.theory] {U T C A B : M}

private theorem growth_exists (U : M) : ∃ T, growth U T := by
  obtain ⟨c,hc,hchoose⟩ := ground_choice_subsets U
  obtain ⟨Q,hQ⟩ := ground_powerset U
  have step (A : M) : ∃! B, addOne U c A B := by
    obtain ⟨B,hB⟩ := ground_separate U
      (belongsF 3 2 ⊔ exQ (allQ (iffQ (belongsF 5 4) (belongsF 5 0 ⊓ notQ (belongsF 5 2))) ⊓
        graphAtF 1 4 3)) ![U,c,A]
    have h : addOne U c A B := by
      intro x
      simp only [hB, allQ, exQ, iffQ, notQ, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_not,
        BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_belongs, realize_graphAt]
      rfl
    exact ⟨B,h,fun D hd => extensionality fun y => (hd y).trans (h y).symm⟩
  obtain ⟨_,T,ht,hT⟩ := ground_function Q addOneF ![U,c]
    (fun A _ => by simp only [realize_addOne]; exact step A)
  refine ⟨T,fun A hA => ?_⟩
  obtain ⟨B,_,hAB,hun⟩ := ht.1.2 A ((hQ A).mpr hA)
  have hb := (realize_addOne U c A B).mp ((hT A ((hQ A).mpr hA) B).mp hAB)
  refine ⟨B,hAB,hun,fun x hx => (hb x).mpr ⟨hA x hx,.inl hx⟩,
    fun x hx => ((hb x).mp hx).1,?_⟩
  intro hne
  obtain ⟨S,hS⟩ := ground_separate U (notQ (belongsF 1 0)) ![A]
  have hs (y : M) : belongs y S ↔ belongs y U ∧ ¬ belongs y A := by
    simp only [hS,notQ,BoundedFormula.realize_not,realize_belongs]
    rfl
  have hneS : ∃ x, belongs x S := by
    by_contra hn
    exact hne fun x hx => by
      by_contra ha
      exact hn ⟨x,(hs x).mpr ⟨hx,ha⟩⟩
  obtain ⟨x,hx,hu⟩ := hchoose S (fun z hz => ((hs z).mp hz).1) hneS
  obtain ⟨hxu,hxa⟩ := (hs x).mp (hc S x hx).2
  refine ⟨x,(hb x).mpr ⟨hxu,.inr ⟨S,hs,hx⟩⟩,hxa,fun y hy hya => ?_⟩
  obtain ⟨W,hw,hyc⟩ := ((hb y).mp hy).2.resolve_left hya
  have he : W = S := extensionality fun z => (hw z).trans (hs z).symm
  exact hu y (he ▸ hyc)

private theorem smallest_exists (h : growth U T) : ∃ C, leastGroundFamily U T C := by
  obtain ⟨Q,hQ⟩ := ground_powerset U
  obtain ⟨C,hC⟩ := ground_separate Q (allQ (impQ (groundClosedFamilyF 0 2) (belongsF 1 2))) ![T]
  have hc (A : M) : belongs A C ↔ isSubset A U ∧ ∀ D, groundClosedFamily T D → belongs A D := by
    simp only [hC,hQ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_groundClosedFamily,realize_belongs]
    rfl
  refine ⟨C,fun A ha => ((hc A).mp ha).1,⟨?_,?_⟩,
    fun D hd A ha => ((hc A).mp ha).2 D hd⟩
  · intro A ha B hab
    obtain ⟨hA,hmin⟩ := (hc A).mp ha
    obtain ⟨B',_,hu,_,hB,_⟩ := h _ hA
    obtain rfl := hu B hab
    exact (hc B).mpr ⟨hB,fun D hd => hd.1 A (hmin D hd) B hab⟩
  · intro F hf B hb
    apply (hc B).mpr
    constructor
    · intro x hx
      obtain ⟨A,ha,hxa⟩ := (hb x).mp hx
      exact ((hc A).mp (hf A ha)).1 x hxa
    · exact fun D hd => hd.2 F (fun A ha => ((hc A).mp (hf A ha)).2 D hd) B hb

private def good (T C A : M) : Prop :=
  ∀ B, belongs B C → isSubset B A → B ≠ A →
    ∀ B', graphAt T B B' → isSubset B' A

private theorem dichotomy (h : growth U T) (hc : leastGroundFamily U T C)
    (ha : belongs A C) (hgood : good T C A) (hab : graphAt T A B) :
    ∀ D, belongs D C → isSubset D A ∨ isSubset B D := by
  obtain ⟨W,hW⟩ := ground_separate C (isSubsetF 2 0 ⊔ isSubsetF 1 2) ![A,B]
  have hw (D : M) : belongs D W ↔ belongs D C ∧ (isSubset D A ∨ isSubset B D) := by
    simp only [hW, BoundedFormula.realize_sup, realize_isSubset]
    rfl
  have closed : groundClosedFamily T W := by
    constructor
    · intro D hd E hde
      obtain ⟨hdc,hcases⟩ := (hw D).mp hd
      refine (hw E).mpr ⟨hc.closed.1 D hdc E hde,?_⟩
      rcases hcases with hda | hbd
      · by_cases he : D = A
        · subst D
          obtain ⟨_,_,hu,_⟩ := h _ (hc.domain _ ha)
          have heb := (hu E hde).trans (hu B hab).symm
          exact .inr (heb.symm ▸ (show isSubset B B from fun _ => id))
        · exact .inl (hgood D hdc hda he E hde)
      · obtain ⟨E',_,hu,hsub,_⟩ := h _ (hc.domain _ hdc)
        obtain rfl := hu E hde
        exact .inr fun x hx => hsub _ (hbd x hx)
    · intro F hf D hd
      refine (hw D).mpr ⟨hc.closed.2 F (fun E he => ((hw E).mp (hf _ he)).1) D hd,?_⟩
      by_cases hall : ∀ E, belongs E F → isSubset E A
      · left
        intro x hx
        obtain ⟨E,he,hxe⟩ := (hd x).mp hx
        exact hall E he x hxe
      · push Not at hall
        obtain ⟨E,he,hne⟩ := hall
        have hbe := ((hw E).mp (hf E he)).2.resolve_left hne
        exact .inr fun x hx => (hd x).mpr ⟨E,he,hbe x hx⟩
  exact fun D hd => ((hw D).mp (hc.least W closed D hd)).2

private theorem all_good (h : growth U T) (hc : leastGroundFamily U T C) :
    ∀ A, belongs A C → good T C A := by
  obtain ⟨W,hW⟩ := ground_separate C
    (allQ (impQ (belongsF 3 1) (impQ (isSubsetF 3 2) (impQ (notQ (sameF 3 2))
      (allQ (impQ (graphAtF 0 3 4) (isSubsetF 4 2))))))) ![T,C]
  have hw (A : M) : belongs A W ↔ belongs A C ∧ good T C A := by
    simp only [hW,good,allQ,impQ,notQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,realize_same,realize_isSubset,realize_belongs,realize_graphAt]
    rfl
  have closed : groundClosedFamily T W := by
    constructor
    · intro A ha B hab
      obtain ⟨hac,hgood⟩ := (hw A).mp ha
      refine (hw B).mpr ⟨hc.closed.1 A hac B hab,?_⟩
      intro D hd hdb hne E hde
      obtain ⟨_,_,hu,hsub,_⟩ := h _ (hc.domain _ hac)
      obtain rfl := hu B hab
      rcases dichotomy h hc hac hgood hab D hd with hda | hbd
      · by_cases he : D = A
        · subst D
          obtain rfl := hu E hde
          exact fun _ => id
        · exact fun x hx => hsub _ (hgood D hd hda he E hde _ hx)
      · exact (hne (extensionality fun x => ⟨hdb x,hbd x⟩)).elim
    · intro F hf A ha
      refine (hw A).mpr ⟨hc.closed.2 F (fun D hd => ((hw D).mp (hf _ hd)).1) A ha,?_⟩
      intro B hb hba hne E hbe
      have hmem : ∃ D, belongs D F ∧ ¬ isSubset D B := by
        by_contra hn
        apply hne
        apply extensionality
        intro x
        refine ⟨hba x,fun hx => ?_⟩
        obtain ⟨D,hd,hxd⟩ := (ha x).mp hx
        by_contra hxb
        exact hn ⟨D,hd,fun hdb => hxb (hdb x hxd)⟩
      obtain ⟨D,hd,hnd⟩ := hmem
      obtain ⟨hdc,hgood⟩ := (hw D).mp (hf _ hd)
      obtain ⟨D',hdd,_,hsub,_⟩ := h _ (hc.domain _ hdc)
      have hbd := (dichotomy h hc hdc hgood hdd B hb).resolve_right
        (fun hd'b => hnd fun x hx => hd'b x (hsub x hx))
      have hne' : B ≠ D := fun he => hnd (he ▸ (show isSubset B B from fun _ => id))
      exact fun x hx => (ha x).mpr ⟨D,hd,hgood B hb hbd hne' E hbe x hx⟩
  exact fun A ha => ((hw A).mp (hc.least W closed A ha)).2

private theorem least_cut (h : growth U T) (hc : leastGroundFamily U T C)
    (S : M) (hs : isSubset S U) (hne : ∃ x, belongs x S) :
    ∃ x, belongs x S ∧ ∃ B, belongs B C ∧ belongs x B ∧
      ∀ y, belongs y S → y ≠ x → ¬belongs y B := by
  obtain ⟨F,hF⟩ := ground_separate C
    (allQ (impQ (belongsF 2 0) (notQ (belongsF 2 1)))) ![S]
  have hf (D : M) : belongs D F ↔ belongs D C ∧ ∀ x, belongs x S → ¬belongs x D := by
    simp only [hF, allQ, impQ, notQ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_belongs]
    rfl
  obtain ⟨A,hA⟩ := ground_union F
  have hac := hc.closed.2 F (fun D hd => ((hf D).mp hd).1) A hA
  have hmiss (x : M) (hx : belongs x S) : ¬belongs x A := by
    intro hxa
    obtain ⟨D,hd,hxd⟩ := (hA x).mp hxa
    exact ((hf D).mp hd).2 x hx hxd
  have hproper : ¬ isSubset U A := by
    obtain ⟨x,hx⟩ := hne
    exact fun hsub => hmiss x hx (hsub x (hs x hx))
  obtain ⟨B,hab,_,_,_,hnew⟩ := h A (hc.domain A hac)
  obtain ⟨x,hxb,hxa,hx⟩ := hnew hproper
  have hbc := hc.closed.1 A hac B hab
  have hxs : belongs x S := by
    by_contra hn
    have hbf : belongs B F := by
      refine (hf B).mpr ⟨hbc,fun y hy hyb => ?_⟩
      exact hn ((hx y hyb (hmiss y hy)) ▸ hy)
    exact hxa ((hA x).mpr ⟨B,hbf,hxb⟩)
  exact ⟨x,hxs,B,hbc,hxb,fun y hy hne' hyb => hne' (hx y hyb (hmiss y hy))⟩

/-- The ground choice axiom gives a well-order coded by a set in that
same structure. The claim concerns all subsets internal to it. -/
theorem ground_wellOrder (U : M) : ∃ R, groundWellOrder U R := by
  obtain ⟨T,h⟩ := growth_exists U
  obtain ⟨C,hc⟩ := smallest_exists h
  obtain ⟨R,hR⟩ := ground_graph U U
    (exQ (belongsF 3 0 ⊓ (belongsF 1 3 ⊓ notQ (belongsF 2 3)))) ![C]
  have hr (x y : M) : graphAt R x y ↔ belongs x U ∧ belongs y U ∧
      ∃ A, belongs A C ∧ belongs x A ∧ ¬belongs y A := by
    simp only [exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_belongs] at hR
    constructor
    · rintro ⟨p,hp,hxy⟩
      obtain ⟨a,ha,b,hb,hw,hpair⟩ := (hR p).mp hp
      obtain ⟨rfl,rfl⟩ := hxy.inj hpair
      exact ⟨ha,hb,hw⟩
    · rintro ⟨hx,hy,hw⟩
      obtain ⟨p,hp⟩ := pairCode_exists x y
      exact ⟨p,(hR p).mpr ⟨x,hx,y,hy,hw,hp⟩,hp⟩
  refine ⟨R,fun x y hxy => ⟨((hr x y).mp hxy).1,((hr x y).mp hxy).2.1⟩,?_,?_,?_⟩
  · intro x hxx
    obtain ⟨_,_,A,_,hx,hn⟩ := (hr x x).mp hxx
    exact hn hx
  · intro x y z hxy hyz
    obtain ⟨hx,_,A,ha,hxa,hya⟩ := (hr x y).mp hxy
    obtain ⟨_,hz,B,hb,hyb,hzb⟩ := (hr y z).mp hyz
    obtain ⟨A',haa,_,hsub,_⟩ := h A (hc.domain A ha)
    have hb' := (dichotomy h hc ha (all_good h hc A ha) haa B hb).resolve_left
      (fun hba => hya (hba _ hyb))
    exact (hr x z).mpr ⟨hx,hz,B,hb,hb' _ (hsub _ hxa),hzb⟩
  · intro S hs hne
    obtain ⟨x,hxs,B,hbc,hxb,hmin⟩ := least_cut h hc S hs hne
    exact ⟨x,hxs,fun y hy hne' => (hr x y).mpr ⟨hs x hxs,hs y hy,B,hbc,hxb,hmin y hy hne'⟩⟩

theorem groundWellOrder.total {R x y : M} (h : groundWellOrder U R)
    (hx : belongs x U) (hy : belongs y U) : x = y ∨ graphAt R x y ∨ graphAt R y x := by
  by_cases he : x = y
  · exact .inl he
  obtain ⟨A,ha⟩ := doubleton_exists x y
  have hxa := (ha x).mpr (.inl rfl)
  have hya := (ha y).mpr (.inr rfl)
  have hs : isSubset A U := by
    intro z hz
    rcases (ha z).mp hz with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨z,hz,hmin⟩ := h.2.2.2 A hs ⟨x,hxa⟩
  rcases (ha z).mp hz with rfl | rfl
  · exact .inr (.inl (hmin _ hya (Ne.symm he)))
  · exact .inr (.inr (hmin _ hxa he))

end Michael.Internal
