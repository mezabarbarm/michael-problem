module

public import Michael.Forcing.GroundNameOperations
public import Michael.Forcing.GroundFormulaImage
public import Michael.Forcing.GroundModelSeparation

/-!
# Collecting witnesses in the generic extension

For every pair of a possible source name and a condition, collect a
ground pool containing a witness whenever that condition forces the
relation with some name. A single internal union bounds the witnesses.
Apply the range predicate to the pool in the extension using
the truth lemma. This makes every collected value an actual output.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R U : M}

private def witnessAtPair (P R a : M) (φ : Code (n+2)) (v : Fin n → M) (y : M) : Prop :=
  ∃ x p, pairCode a x p ∧ groundName P y ∧
    groundForces P R φ p (Fin.snoc (Fin.snoc v x) y)

/-- The coordinates after v are P, R, the index pair, a pool, and y.
The last two quantified coordinates are the source name and condition. -/
private def witnessAtPairF (φ : Code (n+2)) : Code (n+5) :=
  let P := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let R := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc
  let a := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc
  let y := (Fin.last (n+4)).castSucc.castSucc
  let x := (Fin.last (n+5)).castSucc
  let p := Fin.last (n+6)
  let b : Fin (n+2) → Fin (n+7) :=
    Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) x) y
  exQ (exQ (pairCodeF a x p ⊓ (groundNameF P y ⊓ groundForcesF φ P R p b)))

private theorem realize_witnessAtPair (φ : Code (n+2)) (v : Fin n → M) (P R a W y : M) :
    (witnessAtPairF φ).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v P) R) a) W) y) ↔
      witnessAtPair P R a φ v y := by
  simp only [witnessAtPairF, witnessAtPair, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_groundName, realize_groundForces,
    Fin.comp_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  refine exists_congr fun x => exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

private def witnessPoolF (φ : Code (n+2)) : Code (n+4) :=
  namePoolF (Fin.last (n+3)) (Fin.last n).castSucc.castSucc.castSucc ⊓
    impQ (exQ (witnessAtPairF φ))
      (exQ (belongsF (Fin.last (n+4)) (Fin.last (n+3)).castSucc ⊓ witnessAtPairF φ))

private theorem realize_witnessPool (φ : Code (n+2)) (v : Fin n → M) (P R a W : M) :
    (witnessPoolF φ).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v P) R) a) W) ↔
      namePool W P ∧ ((∃ y, witnessAtPair P R a φ v y) →
        ∃ y, belongs y W ∧ witnessAtPair P R a φ v y) := by
  simp only [witnessPoolF, exQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, realize_witnessAtPair,
    realize_belongs, realize_namePool, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

private theorem witness_bound (hu : namePool U P) (R : M) (φ : Code (n+2)) (v : Fin n → M) :
    ∃ T, namePool T P ∧ ∀ x, belongs x U → ∀ p, belongs p P →
      (∃ y, groundName P y ∧ groundForces P R φ p (Fin.snoc (Fin.snoc v x) y)) →
      ∃ y, belongs y T ∧ groundForces P R φ p (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨D,hD⟩ := ground_pair_bound U P
  have hs : ∀ a, belongs a D → ∃ W, (witnessPoolF φ).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v P) R) a) W) := by
    intro a _
    by_cases h : ∃ y, witnessAtPair P R a φ v y
    · obtain ⟨y,h⟩ := h
      obtain ⟨_,_,_,⟨W,hy,hw⟩,_⟩ := id h
      exact ⟨W,(realize_witnessPool φ v P R a W).mpr ⟨hw,fun _ => ⟨y,hy,h⟩⟩⟩
    · exact ⟨U,(realize_witnessPool φ v P R a U).mpr ⟨hu,fun h' => (h h').elim⟩⟩
  obtain ⟨B,hB⟩ := ground_collection D (witnessPoolF φ) (Fin.snoc (Fin.snoc v P) R) hs
  obtain ⟨C,hC⟩ := ground_separate B (namePoolF 1 0) ![P]
  simp only [realize_namePool] at hC
  have hc : ∀ W, belongs W C ↔ belongs W B ∧ namePool W P := hC
  obtain ⟨T,hT⟩ := ground_union C
  refine ⟨T,?_,?_⟩
  · intro y hy a ha
    obtain ⟨W,hw,hyW⟩ := (hT y).mp hy
    obtain ⟨z,hz,hrest⟩ := ((hc W).mp hw).2 y hyW a ha
    exact ⟨z,(hT z).mpr ⟨W,hw,hz⟩,hrest⟩
  · rintro x hx p hp ⟨y,hy,hf⟩
    obtain ⟨a,ha⟩ := pairCode_exists x p
    obtain ⟨W,hw,hpool⟩ := hB a (hD x hx p hp a ha)
    obtain ⟨hW,hpick⟩ := (realize_witnessPool φ v P R a W).mp hpool
    obtain ⟨z,hz,x',p',ha',_,hf'⟩ := hpick ⟨y,x,p,ha,hy,hf⟩
    obtain ⟨rfl,rfl⟩ := ha.inj ha'
    exact ⟨z,(hT z).mpr ⟨W,(hc W).mpr ⟨hw,hW⟩,hz⟩,hf'⟩

namespace GroundGeneric
variable {G : Set M} (hg : GroundGeneric P R G) (ho : preorderOn P R)

/-- A collecting set in the extension whose elements are all actual
outputs. The relation need not be total or single-valued. -/
theorem collecting_range (A : hg.Extension ho) (φ : Code (n+2)) (v : Fin n → hg.Extension ho) :
    ∃ B, (∀ x, belongs x A → (∃ y, φ.Realize default (Fin.snoc (Fin.snoc v x) y)) →
        ∃ y, belongs y B ∧ φ.Realize default (Fin.snoc (Fin.snoc v x) y)) ∧
      ∀ y, belongs y B → ∃ x, belongs x A ∧ φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho A
  obtain ⟨U,ha,hu⟩ := a.property
  choose w hw using fun i => hg.interpret_surjective ho (v i)
  have hv : hg.interpret ho ∘ w = v := funext hw
  have ht (x y : GroundName P) := hg.truth ho φ (Fin.snoc (Fin.snoc w x) y)
  simp only [Fin.comp_snoc,hv] at ht
  obtain ⟨T,hT,hbound⟩ := witness_bound hu R φ (Subtype.val ∘ w)
  obtain ⟨b,_,hb⟩ := hg.pool_cut ho hT (groundImageFormula φ)
    (Fin.snoc v (hg.interpret ho a))
  simp only [realize_groundImageFormula] at hb
  refine ⟨hg.interpret ho b,?_,fun y hy => ((hb y).mp hy).2⟩
  rintro x hx ⟨y,hy⟩
  obtain ⟨s,_,z,hz,rfl⟩ := (hg.belongs_iff_entry ho x a).mp (id hx)
  obtain ⟨c,rfl⟩ := hg.interpret_surjective ho y
  let d : GroundName P := ⟨z,a.property.child hz⟩
  obtain ⟨p,hp,hf⟩ := (ht d c).mp hy
  obtain ⟨u,huT,hf'⟩ := hbound z (hu.child_mem ha hz) p (hg.domain hp) ⟨c.val,c.property,hf⟩
  let e : GroundName P := ⟨u,T,huT,hT⟩
  have he := (ht d e).mpr ⟨p,hp,hf'⟩
  exact ⟨hg.interpret ho e,(hb _).mpr ⟨⟨e,huT,rfl⟩,hg.interpret ho d,hx,he⟩,he⟩

end GroundGeneric
end Michael.Internal
