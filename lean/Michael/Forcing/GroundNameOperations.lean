module

public import Michael.Forcing.GroundReplacement
public import Michael.Forcing.GroundModelEntries

/-!
# Internal constructions of names

A definable relation on a ground set of names and the set of conditions
is again a name. Enlarging a pool by one such name is an internal set
operation. The empty, pair and union names below use this construction.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R U x y t : M} {n : ℕ}

theorem groundName.of_entries (hU : namePool U P)
    (h : ∀ a, belongs a x → nameEntry a U P) : groundName P x := by
  obtain ⟨S,hS⟩ := doubleton_exists x x
  obtain ⟨W,hW⟩ := ground_union₂ U S
  have hUW : isSubset U W := fun z hz => (hW z).mpr (.inl hz)
  refine ⟨W,(hW x).mpr (.inr ((hS x).mpr (.inl rfl))),?_⟩
  intro z hz a ha
  have he : nameEntry a U P := by
    rcases (hW z).mp hz with hz|hz
    · exact hU z hz a ha
    · have hz' : z = x := ((hS z).mp hz).elim id id
      exact h a (hz' ▸ ha)
  obtain ⟨v,hv,s,hs,hvs⟩ := he
  exact ⟨v,hUW v hv,s,hs,hvs⟩

/-- Every definable relation on U × P is represented by a ground name. -/
theorem ground_relation_name (hU : namePool U P) (φ : Code (n+2)) (v : Fin n → M) :
    ∃ y, groundName P y ∧ ∀ z s,
      graphAt y z s ↔ belongs z U ∧ belongs s P ∧
        φ.Realize default (Fin.snoc (Fin.snoc v z) s) := by
  obtain ⟨y,hy⟩ := ground_graph U P φ v
  have hn : groundName P y := groundName.of_entries hU (by
    intro a ha
    obtain ⟨z,hz,s,hs,_,hp⟩ := (hy a).mp ha
    exact ⟨z,hz,s,hs,hp⟩)
  refine ⟨y,hn,fun z s => ?_⟩
  constructor
  · rintro ⟨a,ha,hp⟩
    obtain ⟨z',hz,s',hs,hφ,hp'⟩ := (hy a).mp ha
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact ⟨hz,hs,hφ⟩
  · rintro ⟨hz,hs,hφ⟩
    obtain ⟨a,ha⟩ := pairCode_exists z s
    exact ⟨a,(hy a).mpr ⟨z,hz,s,hs,hφ,ha⟩,ha⟩

theorem ground_empty_name (P : M) : ∃ e, groundName P e ∧ isEmptySet e := by
  obtain ⟨e,he⟩ := ground_separate P (.falsum : Code 1) (default : Fin 0 → M)
  have hempty : isEmptySet e := fun z hz => ((he z).mp hz).2
  have hpool : namePool e P := fun z hz => (hempty z hz).elim
  exact ⟨e,groundName.of_entries hpool (fun z hz => (hempty z hz).elim),hempty⟩

theorem ground_pair_name (hx : groundName P x) (hy : groundName P y) (ht : belongs t P) :
    ∃ d, groundName P d ∧ ∀ z s, graphAt d z s ↔ (z = x ∨ z = y) ∧ s = t := by
  obtain ⟨U,hxU,hU⟩ := hx
  obtain ⟨V,hyV,hV⟩ := hy
  obtain ⟨W,hW,hWV⟩ := hU.union hV
  obtain ⟨d,hd,hd'⟩ := ground_relation_name hW
    ((sameF 3 0 ⊔ sameF 3 1) ⊓ sameF 4 2) ![x,y,t]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_same] at hd'
  refine ⟨d,hd,fun z s => (hd' z s).trans ?_⟩
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hz,rfl⟩
    refine ⟨?_,ht,hz,rfl⟩
    rcases hz with rfl|rfl
    · exact (hWV _).mpr (.inl hxU)
    · exact (hWV _).mpr (.inr hyV)

theorem ground_union_name (ho : preorderOn P R) (hx : groundName P x) :
    ∃ d, groundName P d ∧ ∀ z p, graphAt d z p ↔
      ∃ y s q, graphAt x y s ∧ graphAt y z q ∧ graphAt R p s ∧ graphAt R p q := by
  obtain ⟨U,hxU,hU⟩ := hx
  obtain ⟨d,hd,hd'⟩ := ground_relation_name hU
    (exQ (exQ (exQ (graphAtF 0 4 5 ⊓
      (graphAtF 4 2 6 ⊓ (graphAtF 1 3 5 ⊓ graphAtF 1 3 6)))))) ![x,R]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_graphAt] at hd'
  refine ⟨d,hd,fun z p => (hd' z p).trans ?_⟩
  constructor
  · exact fun h => h.2.2
  · rintro ⟨y,s,q,hxy,hyz,hps,hpq⟩
    exact ⟨hU.child_mem (hU.child_mem hxU hxy) hyz,(ho.2.1 p s hps).1,
      y,s,q,hxy,hyz,hps,hpq⟩

end Michael.Internal
