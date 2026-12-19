module

public import Michael.Forcing.GroundModelEmbedding
public import Michael.Forcing.GroundModelSeparation
public import Michael.Forcing.GroundFormulaImage

/-!
# The quotient has no new ordinals

For each name pool collect the ordinals whose checked names are forced
equal to a name in that pool by some condition. The pair (name, condition)
determines the ordinal uniquely, so Replacement in the ground applies.
An ordinal strictly above all those ordinals cannot be a member of the
value of any name in the pool. Comparability in the quotient finishes
the proof without external well-foundedness or an ambient rank assignment.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t U D x y : M} {G : Set M}

theorem ordinalSet.member (h : ordinalSet x) (hy : belongs y x) : ordinalSet y :=
  ⟨h.2 y hy,fun z hz => h.2 z (h.1 y hy z hz)⟩

private def comparable (x y : M) : Prop := belongs x y ∨ x = y ∨ belongs y x

private def comparableF (x y : Fin n) : Code n :=
  belongsF x y ⊔ (sameF x y ⊔ belongsF y x)

private theorem realize_comparable (x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (comparableF x y).Realize a v ↔ comparable (v x) (v y) := by
  simp only [comparableF,comparable,BoundedFormula.realize_sup,realize_belongs,realize_same]

/-- A possible old ordinal at a given pair (name, condition). -/
private def ordinalAt (P R t d β : M) : Prop :=
  ordinalSet β ∧ ∃ z p a, pairCode d z p ∧ checkedName P t β a ∧ groundForceEq P R p z a

private def ordinalAtF (P R t d β : Fin n) : Code n :=
  let z := (Fin.last n).castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  ordinalSetF β ⊓ exQ (exQ (exQ
    (pairCodeF d.castSucc.castSucc.castSucc z p ⊓
      (checkedNameF P.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc
        β.castSucc.castSucc.castSucc a ⊓
      groundForceEqF P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc p z a))))

private theorem realize_ordinalAt (P R t d β : Fin n) (a : Empty → M) (v : Fin n → M) :
    (ordinalAtF P R t d β).Realize a v ↔ ordinalAt (v P) (v R) (v t) (v d) (v β) := by
  simp only [ordinalAtF,ordinalAt,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_ordinalSet,realize_pairCode,realize_checkedName,realize_groundForceEq,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

private theorem ordinalAt.unique (ho : forcingOrder P R t) {d β γ : M}
    (h : ordinalAt P R t d β) (h' : ordinalAt P R t d γ) : β = γ := by
  obtain ⟨_,z,p,a,hd,ha,he⟩ := h
  obtain ⟨_,w,q,b,hd',hb,he'⟩ := h'
  obtain ⟨rfl,rfl⟩ := hd.inj hd'
  exact ha.reflect_eq ho hb (he.symm.trans he' ho.preorder)

private theorem old_ordinal_range (ho : forcingOrder P R t) (U : M) :
    ∃ D, (∀ β, belongs β D → ordinalSet β) ∧
      ∀ z, belongs z U → ∀ p, belongs p P → ∀ β, ordinalSet β →
        groundForceEq P R p z (ho.check β).val → belongs β D := by
  obtain ⟨B,hB⟩ := ground_pair_bound U P
  obtain ⟨A,hA⟩ := ground_separate B (exQ (ordinalAtF 0 1 2 3 4)) ![P,R,t]
  simp only [exQ,BoundedFormula.realize_ex,realize_ordinalAt] at hA
  have hA' : ∀ d, belongs d A ↔ belongs d B ∧ ∃ β, ordinalAt P R t d β := hA
  have hu : ∀ d, belongs d A → ∃! β, ordinalAt P R t d β := by
    intro d hd
    obtain ⟨β,hβ⟩ := ((hA' d).mp hd).2
    exact ⟨β,hβ,fun _ hγ => ordinalAt.unique ho hγ hβ⟩
  have hf (d β : M) : (ordinalAtF 0 1 2 3 4).Realize default
      (Fin.snoc (Fin.snoc ![P,R,t] d) β) ↔ ordinalAt P R t d β :=
    realize_ordinalAt _ _ _ _ _ _ _
  obtain ⟨D,hD⟩ := ground_image A (ordinalAtF 0 1 2 3 4) ![P,R,t] (by
    simp only [hf]
    exact hu)
  simp only [hf] at hD
  refine ⟨D,?_,?_⟩
  · intro β hβ
    obtain ⟨_,_,ho,_⟩ := (hD β).mp hβ
    exact ho
  · intro z hz p hp β hβ he
    obtain ⟨d,hd⟩ := pairCode_exists z p
    have h : ordinalAt P R t d β := ⟨hβ,z,p,_,hd,ho.checked β,he⟩
    exact (hD β).mpr ⟨d,(hA' d).mpr ⟨hB z hz p hp d hd,β,h⟩,h⟩

/-- An ordinal strictly above every member of an internal set of ordinals. -/
theorem ground_ordinal_bound (h : ∀ β, belongs β D → ordinalSet β) :
    ∃ B, ordinalSet B ∧ isSubset D B := by
  obtain ⟨S,hS⟩ := ground_union D
  obtain ⟨B,hB⟩ := ground_union₂ D S
  have hord (x : M) (hx : belongs x B) : ordinalSet x := by
    rcases (hB x).mp hx with hd | hs
    · exact h x hd
    obtain ⟨β,hβ,hx⟩ := (hS x).mp hs
    exact (h β hβ).member hx
  refine ⟨B,⟨?_,fun x hx => (hord x hx).1⟩,fun x hx => (hB x).mpr (.inl hx)⟩
  intro x hx y hy
  apply (hB y).mpr
  right
  apply (hS y).mpr
  rcases (hB x).mp hx with hd | hs
  · exact ⟨x,hd,hy⟩
  obtain ⟨β,hβ,hx⟩ := (hS x).mp hs
  exact ⟨β,hβ,(h β hβ).1 x hx y hy⟩

theorem ground_not_self (x : M) : ¬ belongs x x := by
  obtain ⟨S,hS⟩ := doubleton_exists x x
  have hx := (hS x).mpr (.inl rfl)
  obtain ⟨y,hy,hmin⟩ := ground_minimal (show ∃ y, belongs y S from ⟨x,hx⟩)
  have e : y = x := ((hS y).mp hy).elim id id
  subst y
  exact fun h => hmin x h hx

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
include hg ho

/-- Induction on ordinals of the quotient for a formula with parameters. -/
private theorem ordinal_induction (φ : Code (n+1)) (v : Fin n → hg.Extension ho.preorder)
    (h : ∀ x, ordinalSet x → (∀ y, belongs y x → φ.Realize default (Fin.snoc v y)) →
       φ.Realize default (Fin.snoc v x)) :
    ∀ x, ordinalSet x → φ.Realize default (Fin.snoc v x) := by
  intro x hx
  apply h x hx
  intro y hy
  by_contra hn
  obtain ⟨D,hD⟩ := hg.separate ho.preorder x φ.not v
  simp only [BoundedFormula.realize_not] at hD
  obtain ⟨u,hu,hmin⟩ := hg.minimal ho.preorder
    (show ∃ u, belongs u D from ⟨y,(hD y).mpr ⟨hy,hn⟩⟩)
  obtain ⟨hu',hn'⟩ := (hD u).mp hu
  apply hn'
  apply h u (hx.member hu')
  intro z hz
  by_contra hf
  exact hmin z hz ((hD z).mpr ⟨hx.1 u hu' z hz,hf⟩)

theorem ordinal_compare {A B : hg.Extension ho.preorder} (ha : ordinalSet A)
    (hb : ordinalSet B) : belongs A B ∨ A = B ∨ belongs B A := by
  have h (x : hg.Extension ho.preorder) (hx : ordinalSet x)
      (ih : ∀ z, belongs z x → ∀ y, ordinalSet y → comparable z y) :
      ∀ y, ordinalSet y → comparable x y := by
    have h' := hg.ordinal_induction ho (comparableF 0 1) ![x]
    simp only [realize_comparable] at h'
    apply h'
    intro y hy ih'
    change ∀ z, belongs z y → comparable x z at ih'
    change comparable x y
    by_cases hxy : belongs x y
    · exact .inl hxy
    by_cases hyx : belongs y x
    · exact .inr (.inr hyx)
    refine .inr (.inl (hg.extensional ho.preorder (fun z => ⟨fun hz => ?_,fun hz => ?_⟩)))
    · rcases ih z hz y hy with h | rfl | h
      · exact h
      · exact (hyx hz).elim
      · exact (hyx (hx.1 z hz y h)).elim
    · rcases ih' z hz with h | rfl | h
      · exact (hxy (hy.1 z hz x h)).elim
      · exact (hxy hz).elim
      · exact h
  have hi := hg.ordinal_induction (n := 0) ho (allQ (impQ (ordinalSetF 1) (comparableF 0 1))) default
  simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_ordinalSet,realize_comparable] at hi
  exact hi h A ha B hb

theorem no_new_ordinals (A : hg.Extension ho.preorder) (ha : ordinalSet A) :
    ∃ β : M, ordinalSet β ∧ A = hg.embed ho β := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho.preorder A
  obtain ⟨U,haU,hu⟩ := a.property
  obtain ⟨D,hD,hpossible⟩ := old_ordinal_range ho U
  obtain ⟨B,hB,hbound⟩ := ground_ordinal_bound hD
  rcases hg.ordinal_compare ho ha ((hg.embed_ordinal ho B).mpr hB) with h | h | h
  · obtain ⟨β,hm,he⟩ := (hg.belongs_embed_iff ho _ _).mp h
    exact ⟨β,hB.member hm,he⟩
  · exact ⟨B,hB,h⟩
  · obtain ⟨s,_,z,hz,he⟩ := (hg.belongs_iff_entry ho.preorder _ a).mp h
    obtain ⟨p,hp,hf⟩ := (hg.interpret_eq ho.preorder ⟨z,a.property.child hz⟩
      (ho.check B)).mp he.symm
    exact (ground_not_self B (hbound B
      (hpossible z (hu.child_mem haU hz) p (hg.domain hp) B hB hf))).elim

end GroundGeneric
end Michael.Internal
