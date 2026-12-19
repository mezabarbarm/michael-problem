module

public import Michael.First.GroundLabelDecisions

/-!
# Coding countably many Baire witnesses by one Baire witness

Each row has a modulus of continuity obtained by bounding the finitely
many slots it reads. All injections and functions are internal.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSlot (c i k l : M) : Prop :=
  ∃ p, pairCode p i k ∧ graphAt c p l

def groundSlotF (c i k l : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) i.castSucc k.castSucc ⊓ graphAtF c.castSucc (Fin.last n) l.castSucc)

theorem realize_groundSlot (c i k l : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSlotF c i k l).Realize env vec ↔ groundSlot (vec c) (vec i) (vec k) (vec l) := by
  simp only [groundSlotF, groundSlot, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_pairCode, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundArrayRow (w c i z y : M) : Prop :=
  functionGraph y w w ∧ ∀ k l, groundSlot c i k l → ∀ a, graphAt y k a ↔ graphAt z l a

def groundArrayRowF (w c i z y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  functionGraphF y w w ⊓ allQ (allQ (impQ (groundSlotF c.castSucc.castSucc i.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1))) (allQ (iffQ (graphAtF (l3 y) (Fin.last
    n).castSucc.castSucc (Fin.last (n+2))) (graphAtF (l3 z) (Fin.last (n+1)).castSucc (Fin.last
    (n+2)))))))

theorem realize_groundArrayRow (w c i z y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundArrayRowF w c i z y).Realize env vec ↔ groundArrayRow (vec w) (vec c) (vec i) (vec z)
      (vec y) := by
  simp only [groundArrayRowF, groundArrayRow, allQ, impQ, iffQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    realize_functionGraph, realize_groundSlot, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundSlotRule (w c F l a : M) : Prop :=
  belongs a w ∧ ∀ i k y, groundSlot c i k l → graphAt F i y → graphAt y k a

def groundSlotRuleF (w c F l a : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  belongsF a w ⊓ allQ (allQ (allQ (impQ (groundSlotF (l3 c) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc (l3 l)) (impQ (graphAtF (l3 F) (Fin.last n).castSucc.castSucc
    (Fin.last (n+2))) (graphAtF (Fin.last (n+2)) (Fin.last (n+1)).castSucc (l3 a))))))

theorem realize_groundSlotRule (w c F l a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSlotRuleF w c F l a).Realize env vec ↔ groundSlotRule (vec w) (vec c) (vec F) (vec l)
      (vec a) := by
  simp only [groundSlotRuleF, groundSlotRule, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_groundSlot,
    realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundDual (w c e o z x y : M) : Prop :=
  groundArrayRow w c e z x ∧ groundArrayRow w c o z y

def groundDualF (w c e o z x y : Fin n) : Code n :=
  groundArrayRowF w c e z x ⊓ groundArrayRowF w c o z y

theorem realize_groundDual (w c e o z x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundDualF w c e o z x y).Realize env vec ↔ groundDual (vec w) (vec c) (vec e) (vec o) (vec
      z) (vec x) (vec y) := by
  simp only [groundDualF, groundDual, BoundedFormula.realize_inf, realize_groundArrayRow]

def groundArray (w I c : M) : Prop :=
  ∃ J, groundProduct J I w ∧ injectiveGraph c J w

variable [M ⊨ ZFC.theory] {w I c e o i k l z y x F m n' X : M}

theorem ground_array (hw : omegaSet w) (hi : embeds I w) :
    ∃ c, groundArray w I c := by
  obtain ⟨J,hJ,_⟩ := ground_product I w
  obtain ⟨U,hu,_⟩ := ground_product w w
  obtain ⟨c,hc⟩ := (hJ.embeds hu hi (embeds.refl w)).trans
    (embeds_pairs_omega hw (fun p hp => (hu p).mp hp))
  exact ⟨c,J,hJ,hc⟩

theorem groundArray.slot (hc : groundArray w I c) (hi : belongs i I) (hk : belongs k w) :
    ∃! l, groundSlot c i k l := by
  obtain ⟨J,hJ,hc,_⟩ := hc
  obtain ⟨p,hp⟩ := pairCode_exists i k
  obtain ⟨l,_,hl,hu⟩ := hc.2 p ((hJ _).mpr ⟨i,hi,k,hk,hp⟩)
  refine ⟨l,⟨p,hp,hl⟩,?_⟩
  rintro l' ⟨p',hp',hl'⟩
  obtain rfl := hp.unique hp'
  exact hu _ hl'

theorem groundArray.info (hc : groundArray w I c) (hs : groundSlot c i k l) :
    belongs i I ∧ belongs k w ∧ belongs l w := by
  obtain ⟨J,hJ,hc,_⟩ := hc
  obtain ⟨p,hp,hl⟩ := hs
  have hpJ := functionOn.domain (f := c) (A := J) ⟨w,hc⟩ hl
  obtain ⟨_,hi,_,hk,hp'⟩ := (hJ p).mp hpJ
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact ⟨hi,hk,hc.value hpJ hl⟩

theorem groundArray.inj (hc : groundArray w I c) {i' k' : M}
    (hs : groundSlot c i k l) (hs' : groundSlot c i' k' l) : i = i' ∧ k = k' := by
  obtain ⟨_,_,_,hj⟩ := hc
  obtain ⟨p,hp,hl⟩ := hs
  obtain ⟨p',hp',hl'⟩ := hs'
  obtain rfl := hj p p' l ⟨hl,hl'⟩
  exact hp.inj hp'

theorem groundArray.read (hc : groundArray w I c) (hi : belongs i I)
    (hz : functionGraph z w w) : ∃! y, groundArrayRow w c i z y := by
  obtain ⟨y,hy,he⟩ := ground_uniformize w
    (exQ (groundSlotF 0 1 3 5 ⊓ graphAtF 2 5 4)) ![c,i,z] (by
      intro k hk
      obtain ⟨l,hl,_⟩ := hc.slot hi hk
      obtain ⟨a,_,ha,_⟩ := hz.2 _ (hc.info hl).2.2
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_groundSlot,realize_graphAt]
      exact ⟨a,l,hl,ha⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundSlot,
    realize_graphAt] at he
  have hy' : functionGraph y w w := hy.bounded_by (by
    intro k a ha
    obtain ⟨l,hl,ha'⟩ := he k a ha
    exact hz.value (hc.info hl).2.2 ha')
  have hrow : groundArrayRow w c i z y := by
    refine ⟨hy',?_⟩
    intro k l hl a
    have hk := (hc.info hl).2.1
    have hfwd : ∀ a, graphAt y k a → graphAt z l a := by
      intro b hb
      obtain ⟨l',hl',hb'⟩ := he _ _ hb
      obtain rfl := (hc.slot hi hk).unique hl hl'
      exact hb'
    refine ⟨hfwd a,fun h => ?_⟩
    obtain ⟨b,hb,_⟩ := hy.entry hk
    exact hz.single (hc.info hl).2.2 (hfwd _ hb) h ▸ hb
  refine ⟨y,hrow,?_⟩
  intro y' hy''
  apply (show functionOn y' w from ⟨w,hy''.1⟩).ext hy
  intro k hk a
  obtain ⟨l,hl,_⟩ := hc.slot hi hk
  exact (hy''.2 _ _ hl _).trans (hrow.2 _ _ hl a).symm

theorem groundArray.write (hw : omegaSet w) (hX : groundFunctions X w w)
    (hc : groundArray w I c) (hf : functionGraph F I X) :
    ∃ z, belongs z X ∧ ∀ i y, graphAt F i y → groundArrayRow w c i z y := by
  obtain ⟨z,hz,he⟩ := ground_uniformize w (groundSlotRuleF 0 1 2 3 4) ![w,c,F] (by
    intro l _
    simp only [realize_groundSlotRule]
    by_cases hs : ∃ i k, groundSlot c i k l
    · obtain ⟨i,k,hik⟩ := hs
      obtain ⟨hi,hk,_⟩ := hc.info hik
      obtain ⟨y,hy,hy',_⟩ := hf.2 i hi
      obtain ⟨a,ha,ha',_⟩ := ((hX _).mp hy).2 k hk
      refine ⟨a,ha,?_⟩
      intro i' k' y' hs' hy''
      obtain ⟨rfl,rfl⟩ := hc.inj hik hs'
      obtain rfl := hf.single hi hy' hy''
      exact ha'
    obtain ⟨e,hew,_⟩ := hw.1.1
    exact ⟨e,hew,fun i k _ h => (hs ⟨i,k,h⟩).elim⟩)
  simp only [realize_groundSlotRule] at he
  refine ⟨z,(hX z).mpr (hz.bounded_by fun _ _ h => (he _ _ h).1),?_⟩
  intro i y hy
  have hi := functionOn.domain (f := F) (A := I) ⟨X,hf⟩ hy
  have hy' := (hX _).mp (hf.value hi hy)
  refine ⟨hy',?_⟩
  intro k l hs a
  obtain ⟨b,hb,_⟩ := hz.entry (hc.info hs).2.2
  refine ⟨fun ha => ?_,fun ha => (he _ _ ha).2 _ _ _ hs hy⟩
  exact hy'.single (hc.info hs).2.1 ((he _ _ hb).2 _ _ _ hs hy) ha ▸ hb

theorem groundArray.modulus (hw : omegaSet w) (hc : groundArray w I c)
    (hi : belongs i I) (hm : belongs m w) :
    ∃ n, belongs n w ∧ ∀ z z' y y', samePrefix z z' n → groundArrayRow w c i z y →
      groundArrayRow w c i z' y' → samePrefix y y' m := by
  obtain ⟨f,hf,he⟩ := ground_definable_function m w (groundSlotF 0 1 2 3) ![c,i]
    (groundSlot c i) (fun _ _ => realize_groundSlot _ _ _ _ _ _)
    (fun _ hk => hc.slot hi (hw.transitive _ hm _ hk))
    (fun _ _ _ hs => (hc.info hs).2.2)
  obtain ⟨n,hn,hb⟩ := (groundFinite.omega_member hm).values_bounded hw hf
  refine ⟨n,hn,?_⟩
  intro z z' y y' hz hy hy' k hk a
  obtain ⟨l,_,hl,_⟩ := hf.2 k hk
  have hs := (he k hk l).mp hl
  exact (hy.2 _ _ hs _).trans ((hz l (hb _ _ hk hl) a).trans (hy'.2 _ _ hs _).symm)

end Michael.Internal
