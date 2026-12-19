module

public import Michael.Ultra.GroundFiniteLists
public import Michael.Forcing.GroundFiniteUnions

/-!
# The countable row alphabet of the second component

An entry is a pair (m,A) with m a positive natural number of M and
A a finite nonempty family of nondecreasing words of length m. The
length graph is the first projection. Every internal finite set and
function in this definition is computed by M.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w L m A e t : M}

def groundUltraMono (t : M) : Prop :=
  ∀ i j a b, belongs i j → graphAt t i a → graphAt t j b → isSubset a b

def groundUltraMonoF (t : Fin n) : Code n :=
  let t' := t.castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc.castSucc
  let j := (Fin.last (n+1)).castSucc.castSucc
  let a := (Fin.last (n+2)).castSucc
  let b := Fin.last (n+3)
  allQ (allQ (allQ (allQ (impQ (belongsF i j) (impQ (graphAtF t' i a)
    (impQ (graphAtF t' j b) (isSubsetF a b)))))))

theorem realize_groundUltraMono (t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraMonoF t).Realize a v ↔ groundUltraMono (v t) := by
  simp only [groundUltraMonoF,groundUltraMono,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_isSubset,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraRow (w m A : M) : Prop :=
  belongs m w ∧ ¬ isEmptySet m ∧ groundFinite A w ∧ ¬ isEmptySet A ∧
    ∀ t, belongs t A → functionGraph t m w ∧ groundUltraMono t

def groundUltraRowF (w m A : Fin n) : Code n :=
  belongsF m w ⊓ (notQ (isEmptySetF m) ⊓ (groundFiniteF A w ⊓ (notQ (isEmptySetF A) ⊓
    allQ (impQ (belongsF (Fin.last n) A.castSucc)
      (functionGraphF (Fin.last n) m.castSucc w.castSucc ⊓ groundUltraMonoF (Fin.last n))))))

theorem realize_groundUltraRow (w m A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraRowF w m A).Realize a v ↔ groundUltraRow (v w) (v m) (v A) := by
  simp only [groundUltraRowF,groundUltraRow,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_imp,
    realize_belongs,realize_groundFinite,realize_isEmptySet,realize_functionGraph,
    realize_groundUltraMono,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraEntry (w e : M) : Prop :=
  ∃ m A, pairCode e m A ∧ groundUltraRow w m A

def groundUltraEntryF (w e : Fin n) : Code n :=
  exQ (exQ (pairCodeF e.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
    groundUltraRowF w.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))

theorem realize_groundUltraEntry (w e : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraEntryF w e).Realize a v ↔ groundUltraEntry (v w) (v e) := by
  simp only [groundUltraEntryF,groundUltraEntry,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_groundUltraRow,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraEntries (w Ω : M) : Prop := ∀ e, belongs e Ω ↔ groundUltraEntry w e

def groundUltraEntriesF (w Ω : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Ω.castSucc) (groundUltraEntryF w.castSucc (Fin.last n)))

theorem realize_groundUltraEntries (w Ω : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraEntriesF w Ω).Realize a v ↔ groundUltraEntries (v w) (v Ω) := by
  simp only [groundUltraEntriesF,groundUltraEntries,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_groundUltraEntry,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraLengths (w Ω L : M) : Prop :=
  functionGraph L Ω w ∧ ∀ e, belongs e Ω → ∀ m, graphAt L e m ↔ ∃ A, pairCode e m A

def groundUltraLengthsF (w Ω L : Fin n) : Code n :=
  functionGraphF L Ω w ⊓ allQ (impQ (belongsF (Fin.last n) Ω.castSucc) (allQ
    (iffQ (graphAtF L.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (exQ (pairCodeF (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundUltraLengths (w Ω L : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraLengthsF w Ω L).Realize a v ↔ groundUltraLengths (v w) (v Ω) (v L) := by
  simp only [groundUltraLengthsF,groundUltraLengths,allQ,exQ,impQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_functionGraph,
    realize_graphAt,realize_pairCode,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_ultra_entries (hw : omegaSet w) :
    ∃ Ω, groundUltraEntries w Ω ∧ embeds Ω w := by
  obtain ⟨T,ht,_⟩ := ground_sequences w hw
  obtain ⟨D,hd,_⟩ := ground_finite_subsets T w
  obtain ⟨B,hb,_⟩ := ground_product w D
  obtain ⟨Ω,hΩ⟩ := ground_separate B (groundUltraEntryF 0 1) ![w]
  simp only [realize_groundUltraEntry] at hΩ
  have h : groundUltraEntries w Ω := by
    intro e
    refine (hΩ e).trans ⟨And.right,fun he => ⟨?_,he⟩⟩
    obtain ⟨m,A,hpair,hm,_,ha,_,hrow⟩ := he
    exact (hb e).mpr ⟨m,hm,A,(hd A).mpr ⟨fun t hx => (ht t).mpr ⟨m,hm,(hrow t hx).1⟩,ha⟩,hpair⟩
  obtain ⟨W,hW,_⟩ := ground_product w w
  have hc := hd.countable hw (ht.countable hw (embeds.refl w))
  have hc' := (hb.embeds hW (embeds.refl w) hc).trans
    (embeds_pairs_omega hw (fun e he => (hW e).mp he))
  exact ⟨Ω,h,embeds.of_subset (fun e he => ((hΩ e).mp he).1) hc'⟩

theorem groundUltraEntries.lengths (h : groundUltraEntries w Ω) :
    ∃! L, groundUltraLengths w Ω L := by
  obtain ⟨L,hl,he⟩ := ground_definable_function Ω w
    (exQ (pairCodeF 0 1 2)) (default : Fin 0 → M) (fun e m => ∃ A, pairCode e m A)
    (fun _ _ => by simp only [exQ,BoundedFormula.realize_ex,realize_pairCode]; rfl)
    (fun e he => by
      obtain ⟨m,A,hp,_⟩ := (h e).mp he
      exact ⟨m,⟨A,hp⟩,fun _ ⟨_,hp'⟩ => (hp'.inj hp).1⟩)
    (fun e he m ⟨A,hp⟩ => by
      obtain ⟨n,D,hp',hn,_⟩ := (h e).mp he
      exact (hp'.inj hp).1 ▸ hn)
  refine ⟨L,⟨hl,he⟩,?_⟩
  rintro X ⟨hx,hx'⟩
  exact (show functionOn X Ω from ⟨w,hx⟩).ext ⟨w,hl⟩ fun e h' m =>
    (hx' e h' m).trans (he e h' m).symm

theorem groundUltraRow.singleton (hw : omegaSet w) (hm : belongs m w)
    (hn : ¬ isEmptySet m) (ht : functionGraph t m w) (ht' : groundUltraMono t)
    (ha : singletonSet A t) : groundUltraRow w m A := by
  refine ⟨hm,hn,groundFinite.singleton hw ha,fun h => h t ((ha t).mpr rfl),?_⟩
  intro x hx
  obtain rfl := (ha x).mp hx
  exact ⟨ht,ht'⟩

theorem groundUltraEntries.unbounded (h : groundUltraEntries w Ω) (hw : omegaSet w)
    (hl : groundUltraLengths w Ω L) :
    ∀ i, belongs i w → ∃ e, belongs e Ω ∧ ∃ m, graphAt L e m ∧ belongs i m := by
  intro i hi
  obtain ⟨m,hm,hs⟩ := hw.1.2 i hi
  have him := (hs i).mpr (.inr rfl)
  obtain ⟨t,ht,ht'⟩ := ground_definable_function m w (sameF 2 0) ![i]
    (fun _ y => y = i) (fun _ _ => realize_same _ _ _ _)
    (fun _ _ => ⟨i,rfl,fun _ h => h⟩) (fun _ _ _ he => he.symm ▸ hi)
  have hmono : groundUltraMono t := by
    intro a b x y _ hx hy
    have hd : functionOn t m := ⟨w,ht⟩
    obtain rfl := (ht' _ (hd.domain hx) _).mp hx
    obtain rfl := (ht' _ (hd.domain hy) _).mp hy
    exact fun _ => id
  obtain ⟨A,hA⟩ := doubleton_exists t t
  obtain ⟨e,he⟩ := pairCode_exists m A
  have he' := (h e).mpr ⟨m,A,he,groundUltraRow.singleton hw hm
    (fun hn => hn i him) ht hmono (singleton_iff.mpr hA)⟩
  exact ⟨e,he',m,(hl.2 e he' m).mpr ⟨A,he⟩,him⟩

end Michael.Internal
