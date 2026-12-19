module

public import Michael.Forcing.GroundMixing
public import Michael.Forcing.GroundCollapse
public import Michael.Forcing.GroundRegularOrder

/-!
# The maximum principle for the ground forcing translation

Well-order the internal set of conditions carrying witnesses. A condition
selects an index when it lies below that index and is incompatible with
every earlier index. Conditions making such a selection are dense below
a forced existential. Compatible selections agree, so one ground name
witnesses the formula at the original condition.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R D L F p q i j : M}

def groundSelects (R D L p i : M) : Prop :=
  belongs i D ∧ graphAt R p i ∧ ∀ j, graphAt L j i → ¬groundCompatible R p j

def groundSelectsF (R D L p i : Fin n) : Code n :=
  belongsF i D ⊓ (graphAtF R p i ⊓
    allQ (impQ (graphAtF L.castSucc (Fin.last n) i.castSucc)
      (notQ (groundCompatibleF R.castSucc p.castSucc (Fin.last n)))))

theorem realize_groundSelects (R D L p i : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSelectsF R D L p i).Realize a v ↔
      groundSelects (v R) (v D) (v L) (v p) (v i) := by
  simp only [groundSelectsF,groundSelects,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_groundCompatible,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundSelects.agree (h : groundSelects R D L p i) (h' : groundSelects R D L q j)
    (ho : preorderOn P R) (hl : groundWellOrder D L) (hc : groundCompatible R p q) :
    i = j := by
  obtain ⟨r,hrp,hrq⟩ := hc
  rcases hl.total h.1 h'.1 with e | e | e
  · exact e
  · exact (h'.2.2 i e ⟨r,hrq,ho.2.2 _ _ _ hrp h.2.1⟩).elim
  · exact (h.2.2 j e ⟨r,hrp,ho.2.2 _ _ _ hrq h'.2.1⟩).elim

theorem groundSelects.refine (ho : preorderOn P R) (hl : groundWellOrder D L)
    (h : ∃ i, belongs i D ∧ groundCompatible R q i) :
    ∃ r, graphAt R r q ∧ ∃ i, groundSelects R D L r i := by
  obtain ⟨E,hE⟩ := ground_separate D (groundCompatibleF 0 1 2) ![R,q]
  have he (i : M) : belongs i E ↔ belongs i D ∧ groundCompatible R q i := by
    simp only [hE,realize_groundCompatible]
    rfl
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,hm⟩ := hl.minimal (D := E) (fun i hi => ((he i).mp hi).1)
    ⟨j,(he j).mpr hj⟩
  obtain ⟨hi,r,hrq,hri⟩ := (he i).mp hi
  refine ⟨r,hrq,i,hi,hri,?_⟩
  rintro k hki ⟨s,hsr,hsk⟩
  exact hm k hki ((he k).mpr ⟨(hl.1 _ _ hki).1,s,ho.2.2 _ _ _ hsr hrq,hsk⟩)

/-- Refine an internal name assignment by compatible selections, giving
one name which agrees densely with the assigned names. -/
theorem ground_dense_mix (ho : preorderOn P R) (hf : functionOn F D)
    (hn : ∀ i x, graphAt F i x → groundName P x) :
    ∃ y, groundName P y ∧ ∀ q, (∃ i, belongs i D ∧ groundCompatible R q i) →
      ∃ r, graphAt R r q ∧ ∃ i x, graphAt R r i ∧ graphAt F i x ∧ groundForceEq P R r y x := by
  obtain ⟨L,hL⟩ := ground_wellOrder D
  obtain ⟨A,ha,_⟩ := hf.range
  obtain ⟨U,hU,hs⟩ := ground_name_pool (A := A) (P := P) (by
    intro x hx
    obtain ⟨i,he⟩ := (ha _).mp hx
    exact hn i x he)
  let r := fun q x => ∃ i, groundSelects R D L q i ∧ graphAt F i x
  let φ : Code 6 := exQ (groundSelectsF 0 1 2 4 6 ⊓ graphAtF 3 6 5)
  have hr (q x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,D,L,F] q) x) ↔ r q x := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundSelects,realize_graphAt]
    rfl
  have hF := hf.onto ha
  obtain ⟨y,hy,he⟩ := ground_definable_mix ho hU φ ![R,D,L,F] r hr (by
    rintro p x q y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ hc
    obtain rfl := hi.agree hj ho hL hc
    exact hF.1.single hi.1 hx hy)
  refine ⟨y,hy,fun q hq => ?_⟩
  obtain ⟨s,hsq,i,hi⟩ := groundSelects.refine ho hL hq
  obtain ⟨x,hx,he',_⟩ := hF.1.2 i hi.1
  exact ⟨s,hsq,i,x,hi.2.1,he',he s (ho.2.1 _ _ hsq).1 x (hs _ hx) ⟨i,hi,he'⟩⟩

variable {φ : Code (n+1)} {v : Fin n → M}

private theorem witness_graph (P R : M) (φ : Code (n+1)) (v : Fin n → M) :
    ∃ D F, functionOn F D ∧
      (∀ q x, graphAt F q x → groundName P x ∧ groundForces P R φ q (Fin.snoc v x)) ∧
      ∀ q, belongs q P → (∃ x, groundName P x ∧ groundForces P R φ q (Fin.snoc v x)) →
        belongs q D := by
  obtain ⟨D,hD⟩ := ground_witness_set P R φ v
  let w : Fin (n+2) → M := Fin.snoc (Fin.snoc v P) R
  let b : Fin (n+1) → Fin (n+4) := Fin.snoc
    (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+3))
  let i := (Fin.last n).castSucc.castSucc.castSucc
  let ψ := groundNameF i (Fin.last (n+3)) ⊓
    groundForcesF φ i (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc b
  have hψ (q x : M) : ψ.Realize default (Fin.snoc (Fin.snoc w q) x) ↔
      groundName P x ∧ groundForces P R φ q (Fin.snoc v x) := by
    have hv : Fin.snoc (Fin.snoc w q) x ∘ b = Fin.snoc v x := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k <;>
        simp only [b,w,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
    simp only [ψ,BoundedFormula.realize_inf,realize_groundName,realize_groundForces,hv]
    simp only [i,w,Fin.snoc_last,Fin.snoc_castSucc]
  obtain ⟨F,hF,hg⟩ := ground_uniformize D ψ w (by
    intro q hq
    simp only [hψ]
    exact ((hD q).mp hq).2)
  exact ⟨D,F,hF,fun q x h => (hψ q x).mp (hg q x h),
    fun q hq h => (hD q).mpr ⟨hq,h⟩⟩

/-- Substitution for the last argument of a forcing assertion. -/
theorem groundForces.last_congr {x y : M} (h : groundForces P R φ p (Fin.snoc v x))
    (ho : preorderOn P R) (hp : belongs p P) (hv : ∀ i, groundName P (v i))
    (hx : groundName P x) (hy : groundName P y) (he : groundForceEq P R p x y) :
    groundForces P R φ p (Fin.snoc v y) := by
  apply groundForces.transport ho hp h
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · exact hx
    · exact hv j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · exact hy
    · exact hv j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · exact he
    · exact groundForceEq.refl ho hp (hv j)

/-- A single name of the prescribed model realizes the existential at
the same condition. No countability or well-foundedness assumption. -/
theorem groundForces.maximum (h : groundForces P R φ.ex p v)
    (ho : preorderOn P R) (hv : ∀ i, groundName P (v i)) :
    ∃ x, groundName P x ∧ groundForces P R φ p (Fin.snoc v x) := by
  obtain ⟨D,F,hf,hn,hd⟩ := witness_graph P R φ v
  obtain ⟨y,hy,hm⟩ := ground_dense_mix ho hf (fun q x e => (hn q x e).1)
  obtain ⟨hp,hp'⟩ := groundForces_ex_iff.mp h
  refine ⟨y,hy,groundForces.of_dense ho hp ?_⟩
  intro q hq hqp
  obtain ⟨i,hi,hiq,hw⟩ := hp' q hq hqp
  obtain ⟨r,hrq,j,x,hrj,hjx,he⟩ := hm q ⟨i,hd i hi hw,i,hiq,ho.1 i hi⟩
  obtain ⟨hx,hφ⟩ := hn j x hjx
  have hr := (ho.2.1 _ _ hrq).1
  exact ⟨r,hr,hrq,(hφ.strengthen ho hrj).last_congr ho hr hv hx hy he.symm⟩

end Michael.Internal
