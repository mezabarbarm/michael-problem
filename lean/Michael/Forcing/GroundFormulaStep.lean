module

public import Michael.Forcing.GroundFormulaCheck
public import Michael.Forcing.GroundFormulaImage

/-!
# The successor step for the check recursion in a ground model

Collect transitive domains witnessing checks for the members of x.
On their union all checks already exist. After adjoining x, each
argument has a unique value specified by the checked entries of its
members. Replacement supplies one internal graph for the whole domain.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P t x y z : M}

/-- A transitive domain on which the check names are already available. -/
private def checkDomain (P t A : M) : Prop :=
  transitiveSet A ∧ ∀ z, belongs z A → ∃ c, checkedName P t z c

private def checkDomainF (P t A : Fin n) : Code n :=
  transitiveSetF A ⊓ allQ (impQ (belongsF (Fin.last n) A.castSucc)
    (exQ (checkedNameF P.castSucc.castSucc t.castSucc.castSucc
      (Fin.last n).castSucc (Fin.last (n+1)))))

private theorem realize_checkDomain (P t A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (checkDomainF P t A).Realize a v ↔ checkDomain (v P) (v t) (v A) := by
  simp only [checkDomainF, checkDomain, allQ, exQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_transitiveSet, realize_belongs, realize_checkedName, Fin.snoc_last, Fin.snoc_castSucc]

private theorem checked_domain (h : checkedName P t x y) :
    ∃ A, belongs x A ∧ checkDomain P t A := by
  obtain ⟨A,U,f,hx,_,_,hd⟩ := h
  refine ⟨A,hx,hd.2.1,fun z hz => ?_⟩
  obtain ⟨c,hc,hg,_⟩ := hd.2.2.1.1.2 z hz
  exact ⟨c,A,U,f,hz,hc,hg,hd⟩

/-- A one-step check, independent of a particular recursion graph. -/
private def checkedEntries (P t x y : M) : Prop :=
  ∀ r, belongs r y ↔ ∃ z, belongs z x ∧ ∃ c, checkedName P t z c ∧ pairCode r c t

private def checkedEntriesF (P t x y : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) y.castSucc)
    (exQ (belongsF (Fin.last (n+1)) x.castSucc.castSucc ⊓
      exQ (checkedNameF P.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc
        (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓
        pairCodeF (Fin.last n).castSucc.castSucc (Fin.last (n+2))
          t.castSucc.castSucc.castSucc))))

private theorem realize_checkedEntries (P t x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (checkedEntriesF P t x y).Realize a v ↔ checkedEntries (v P) (v t) (v x) (v y) := by
  simp only [checkedEntriesF, checkedEntries, allQ, exQ, iffQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    realize_belongs, realize_pairCode, realize_checkedName, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

private theorem checked_entries_unique {u : M} (h : checkedEntries P t x y)
    (h' : checkedEntries P t x u) : y = u :=
  extensionality fun r => (h r).trans (h' r).symm

private theorem check_has_entries (h : checkedName P t x y) : checkedEntries P t x y := by
  intro r
  refine ⟨h.entry, ?_⟩
  rintro ⟨z,hz,c,hc,hr⟩
  obtain ⟨d,hd,s,hs,hs'⟩ := h.child hz
  obtain rfl := hc.unique hd
  exact (hr.unique hs').symm ▸ hs

/-- The witnesses supplied separately for the members of x can be
bounded by a single transitive ground set of arguments with checks. -/
private theorem common_domain (h : ∀ z, belongs z x → ∃ c, checkedName P t z c) :
    ∃ T, isSubset x T ∧ checkDomain P t T := by
  let φ : Code 4 := belongsF 2 3 ⊓ checkDomainF 0 1 3
  have hφ (z A : M) :
      φ.Realize default (Fin.snoc (Fin.snoc ![P,t] z) A) ↔
        belongs z A ∧ checkDomain P t A := by
    simp only [φ, BoundedFormula.realize_inf, realize_belongs, realize_checkDomain]
    rfl
  have hc : ∀ z, belongs z x → ∃ A, φ.Realize default (Fin.snoc (Fin.snoc ![P,t] z) A) := by
    intro z hz
    obtain ⟨c,hc⟩ := h z hz
    obtain ⟨A,hA⟩ := checked_domain hc
    exact ⟨A,(hφ z A).mpr hA⟩
  obtain ⟨B,hB⟩ := ground_collection x φ ![P,t] hc
  obtain ⟨D,hD⟩ := ground_separate B (checkDomainF 0 1 2) ![P,t]
  simp only [realize_checkDomain] at hD
  have hd : ∀ A, belongs A D ↔ belongs A B ∧ checkDomain P t A := hD
  obtain ⟨T,hT⟩ := ground_union D
  refine ⟨T,?_,?_,?_⟩
  · intro z hz
    obtain ⟨A,hA,hc⟩ := hB z hz
    obtain ⟨hzA,ha⟩ := (hφ z A).mp hc
    exact (hT z).mpr ⟨A,(hd A).mpr ⟨hA,ha⟩,hzA⟩
  · intro w hw z hz
    obtain ⟨A,hA,hwA⟩ := (hT w).mp hw
    exact (hT z).mpr ⟨A,hA,((hd A).mp hA).2.1 w hwA z hz⟩
  · intro w hw
    obtain ⟨A,hA,hwA⟩ := (hT w).mp hw
    exact ((hd A).mp hA).2.2 w hwA

private theorem extended_domain (h : ∀ z, belongs z x → ∃ c, checkedName P t z c) :
    ∃ A, belongs x A ∧ transitiveSet A ∧
      ∀ w, belongs w A → ∀ z, belongs z w → ∃ c, checkedName P t z c := by
  obtain ⟨T,hx,htr,ht⟩ := common_domain h
  obtain ⟨S,hS⟩ := doubleton_exists x x
  have hs := singleton_iff.mpr hS
  obtain ⟨A,hA⟩ := ground_union₂ T S
  have hT : ∀ w, belongs w A → isSubset w T := by
    intro w hw
    rcases (hA w).mp hw with hw|hw
    · exact htr w hw
    · exact ((hs w).mp hw).symm ▸ hx
  exact ⟨A,(hA x).mpr (.inr ((hs x).mpr rfl)),
    fun w hw z hz => (hA z).mpr (.inl (hT w hw z hz)),
    fun w hw z hz => ht z (hT w hw z hz)⟩

/-- The set of pairs of a checked child and t is obtained by Replacement. -/
private theorem entries_exists (h : ∀ z, belongs z x → ∃ c, checkedName P t z c) :
    ∃! y, checkedEntries P t x y := by
  let φ : Code 4 := exQ (checkedNameF 0 1 2 4 ⊓ pairCodeF 3 4 1)
  have hφ (z r : M) : φ.Realize default (Fin.snoc (Fin.snoc ![P,t] z) r) ↔
      ∃ c, checkedName P t z c ∧ pairCode r c t := by
    simp only [φ, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_checkedName, realize_pairCode]
    rfl
  have hc : ∀ z, belongs z x → ∃! r, φ.Realize default (Fin.snoc (Fin.snoc ![P,t] z) r) := by
    intro z hz
    obtain ⟨c,hc⟩ := h z hz
    obtain ⟨r,hr⟩ := pairCode_exists c t
    refine ⟨r,(hφ z r).mpr ⟨c,hc,hr⟩,fun s hs => ?_⟩
    obtain ⟨d,hd,hs'⟩ := (hφ z s).mp hs
    obtain rfl := hc.unique hd
    exact hs'.unique hr
  obtain ⟨y,hy⟩ := ground_image x φ ![P,t] hc
  have he : checkedEntries P t x y := by
    intro r
    simp only [hy, hφ]
  exact ⟨y,he,fun _ h' => checked_entries_unique h' he⟩

/-- A check for x follows from separate checks for its members.
Collection and Replacement produce a single witnessing diagram in M. -/
theorem checkedName_step (ht : belongs t P)
    (h : ∀ z, belongs z x → ∃ y, checkedName P t z y) : ∃ y, checkedName P t x y := by
  obtain ⟨A,hx,htr,hchildren⟩ := extended_domain h
  let φ : Code 4 := checkedEntriesF 0 1 2 3
  have hφ (w u : M) : φ.Realize default (Fin.snoc (Fin.snoc ![P,t] w) u) ↔
      checkedEntries P t w u := realize_checkedEntries _ _ _ _ _ _
  have hc : ∀ w, belongs w A → ∃! u, φ.Realize default (Fin.snoc (Fin.snoc ![P,t] w) u) := by
    intro w hw
    simp only [hφ]
    exact entries_exists (hchildren w hw)
  obtain ⟨U,f,hf,hg⟩ := ground_function A φ ![P,t] hc
  have hr : ∀ w, belongs w A → ∀ u, graphAt f w u ↔ checkedEntries P t w u :=
    fun w hw u => (hg w hw u).trans (hφ w u)
  obtain ⟨y,hy,hxy,_⟩ := hf.1.2 x hx
  refine ⟨y,A,U,f,hx,hy,hxy,ht,htr,hf,?_⟩
  intro w hw u _ hwu r
  apply ((hr w hw u).mp hwu r).trans
  refine exists_congr fun z => and_congr_right fun hz => ?_
  refine exists_congr fun c => and_congr_left' ?_
  have hzA := htr w hw z hz
  rw [hr z hzA]
  refine ⟨check_has_entries,fun he => ?_⟩
  obtain ⟨d,hd⟩ := hchildren w hw z hz
  exact checked_entries_unique (check_has_entries hd) he ▸ hd

end Michael.Internal
