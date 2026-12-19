module

public import Michael.First.GroundLabelParameters

/-!
# Continuous parameters for the next ordered test

The first move specifies a bound, an extension of the address, and a
threshold. A single Baire parameter codes all three choices.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelMove (X P G c h r N : M) : Prop :=
  belongs h X ∧ ∃ a b, belongs a X ∧ atomLookup P c h a ∧ pairCode b r N ∧ graphAt G a b

def groundLabelMoveF (X P G c h r N : Fin n) : Code n :=
  belongsF h X ⊓ exQ (exQ (belongsF (Fin.last n).castSucc X.castSucc.castSucc ⊓ (atomLookupF
    P.castSucc.castSucc c.castSucc.castSucc h.castSucc.castSucc (Fin.last n).castSucc ⊓ (pairCodeF
    (Fin.last (n+1)) r.castSucc.castSucc N.castSucc.castSucc ⊓ graphAtF G.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundLabelMove (X P G c h r N : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelMoveF X P G c h r N).Realize env vec ↔ groundLabelMove (vec X) (vec P) (vec G)
      (vec c) (vec h) (vec r) (vec N) := by
  simp only [groundLabelMoveF, groundLabelMove, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_belongs, realize_atomLookup, realize_pairCode,
    realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelConstraint (w d v h r N x y : M) : Prop :=
  groundLabelOutside v d h y ∧ groundLabelDemand w d r N x y

def groundLabelConstraintF (w d v h r N x y : Fin n) : Code n :=
  groundLabelOutsideF v d h y ⊓ groundLabelDemandF w d r N x y

theorem realize_groundLabelConstraint (w d v h r N x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelConstraintF w d v h r N x y).Realize env vec ↔ groundLabelConstraint (vec w) (vec
      d) (vec v) (vec h) (vec r) (vec N) (vec x) (vec y) := by
  simp only [groundLabelConstraintF, groundLabelConstraint, BoundedFormula.realize_inf,
    realize_groundLabelOutside, realize_groundLabelDemand]

def groundLabelContinuation (w X d v R P G a y z : M) : Prop :=
  ∃ b x p c, pairCode a b x ∧ pairCode b p c ∧ atomLookup R p y z ∧ ∃ h r N, groundLabelMove X P G
    c h r N ∧ groundLabelConstraint w d v h r N x y

def groundLabelContinuationF (w X d v R P G a y z : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (pairCodeF (l4 a) (l3 (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc ⊓
    (pairCodeF (l3 (Fin.last n)) (Fin.last (n+2)).castSucc (Fin.last (n+3)) ⊓ (atomLookupF (l4 R)
    (Fin.last (n+2)).castSucc (l4 y) (l4 z) ⊓ exQ (exQ (exQ (groundLabelMoveF (l7 X) (l7 P) (l7 G)
    (l3 (Fin.last (n+3))) (Fin.last (n+4)).castSucc.castSucc (Fin.last (n+5)).castSucc (Fin.last
    (n+6)) ⊓ groundLabelConstraintF (l7 w) (l7 d) (l7 v) (Fin.last (n+4)).castSucc.castSucc
    (Fin.last (n+5)).castSucc (Fin.last (n+6)) (l5 (Fin.last (n+1))) (l7 y))))))))))

theorem realize_groundLabelContinuation (w X d v R P G a y z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelContinuationF w X d v R P G a y z).Realize env vec ↔ groundLabelContinuation (vec
      w) (vec X) (vec d) (vec v) (vec R) (vec P) (vec G) (vec a) (vec y) (vec z) := by
  simp only [groundLabelContinuationF, groundLabelContinuation, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_atomLookup, realize_groundLabelMove,
    realize_groundLabelConstraint, Fin.snoc_last, Fin.snoc_castSucc]

structure groundLabelOpening (w X A u P G : M) : Prop where
  read : ∀ c, belongs c X → ∃ h r N, groundLabelMove X P G c h r N
  info : ∀ c h r N, groundLabelMove X P G c h r N →
    belongs h X ∧ belongs r A ∧ isSubset u r ∧ belongs N w
  write : ∀ h r N, belongs h X → belongs r A → isSubset u r → belongs N w →
    ∃ c, belongs c X ∧ groundLabelMove X P G c h r N
  modulus : ∀ m, belongs m w → ∃ n, belongs n w ∧ ∀ c h r N c' h' r' N',
    samePrefix c c' n → groundLabelMove X P G c h r N → groundLabelMove X P G c' h' r' N' →
    samePrefix h h' m ∧ r = r' ∧ N = N'

variable [M ⊨ ZFC.theory] {w X A d u P G c h r N v x y : M}

theorem ground_label_opening (H : groundLabelSpace w A d X) (hu : belongs u A) :
    ∃ P G, groundLabelOpening w X A u P G := by
  have hw := H.1
  obtain ⟨U,hU⟩ := ground_separate A (isSubsetF 0 1) ![u]
  simp only [realize_isSubset] at hU
  change ∀ r, belongs r U ↔ belongs r A ∧ isSubset u r at hU
  obtain ⟨D,hD,_⟩ := ground_product U w
  obtain ⟨W,hW,_⟩ := ground_product w w
  have hUw : embeds U w := embeds.of_subset (fun _ h => ((hU _).mp h).1) ⟨d,H.index⟩
  have hDw := (hD.embeds hW hUw (embeds.refl w)).trans
    (embeds_pairs_omega hw (fun p hp => (hW p).mp hp))
  obtain ⟨e,he,_⟩ := hw.1.1
  obtain ⟨b,hb⟩ := pairCode_exists u e
  have hbD := (hD _).mpr ⟨u,(hU _).mpr ⟨hu,fun _ h => h⟩,e,he,hb⟩
  obtain ⟨G,hG⟩ := ground_baire_digit hw H.labels hDw hbD
  obtain ⟨P,hP⟩ := ground_baire_pair hw H.labels
  refine ⟨P,G,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨h,a,hh,ha,hc'⟩ := hP.read c hc
    obtain ⟨b,hb,hb',_⟩ := hG.graph.1.2 a ha
    obtain ⟨r,_,N,_,hr⟩ := (hD b).mp hb
    exact ⟨h,r,N,hh,a,b,ha,hc',hr,hb'⟩
  · rintro c h r N ⟨hh,a,b,ha,_,hb,hb'⟩
    obtain ⟨_,hr,_,hn,hp⟩ := (hD _).mp (hG.graph.1.value ha hb')
    obtain ⟨rfl,rfl⟩ := hb.inj hp
    exact ⟨hh,((hU _).mp hr).1,((hU _).mp hr).2,hn⟩
  · intro h r N hh hr hur hn
    obtain ⟨b,hb⟩ := pairCode_exists r N
    obtain ⟨a,ha,ha'⟩ := hG.graph.2 b ((hD _).mpr ⟨r,(hU _).mpr ⟨hr,hur⟩,N,hn,hb⟩)
    obtain ⟨c,hc,hc'⟩ := hP.write _ _ hh ha
    exact ⟨c,hc,hh,a,b,ha,hc',hb,ha'⟩
  · intro m hm
    obtain ⟨l,hl,hl'⟩ := hG.modulus
    obtain ⟨k,hk,hmk,hlk⟩ := hw.bound_step hm hl
    obtain ⟨n,hn,hn'⟩ := hP.modulus k hk
    refine ⟨n,hn,?_⟩
    rintro c h r N c' h' r' N' hc ⟨_,a,b,_,hp,hb,hg⟩ ⟨_,a',b',_,hp',hb',hg'⟩
    obtain ⟨hh,ha⟩ := hn' _ _ _ _ _ _ hc hp hp'
    obtain rfl := hl' _ _ _ _ (fun i hi => ha i ((hw.member_ordinal hk).1 _ hlk i hi)) hg hg'
    exact ⟨fun i hi => hh i (hmk _ hi),hb.inj hb'⟩

theorem groundLabelOpening.unique (H : groundLabelSpace w A d X)
    (ho : groundLabelOpening w X A u P G) (hc : groundLabelMove X P G c h r N)
    {h' r' N' : M} (hc' : groundLabelMove X P G c h' r' N') :
    h = h' ∧ r = r' ∧ N = N' := by
  have he (m : M) (hm : belongs m w) : samePrefix h h' m ∧ r = r' ∧ N = N' := by
    obtain ⟨_,_,hn⟩ := ho.modulus _ hm
    exact hn _ _ _ _ _ _ _ _ (.refl _ _) hc hc'
  obtain ⟨e,he',_⟩ := H.1.1.1
  refine ⟨?_,(he _ he').2⟩
  apply (show functionOn h w from ⟨w,H.label hc.1⟩).ext ⟨w,H.label hc'.1⟩
  intro i hi a
  obtain ⟨j,hj,hij⟩ := H.1.1.2 i hi
  exact (he j hj).1 i ((hij _).mpr (.inr rfl)) a

theorem groundLabelConstraint.closed (H : groundLabelSpace w A d X)
    (happ : ∀ m, belongs m w → ∃ h' x' y', groundLabelConstraint w d v h' r N x' y' ∧
      samePrefix h h' m ∧ samePrefix x x' m ∧ samePrefix y y' m) :
    groundLabelConstraint w d v h r N x y := by
  have hw := H.1
  constructor
  · intro s k hk hs a b ha hb
    obtain ⟨l,hl,hkl⟩ := hw.1.2 _ (H.index.1.value (H.indexDomain.domain hk) hk)
    obtain ⟨_,_,_,h',hh,_,hy⟩ := happ l hl
    have hkl' := (hkl k).mpr (.inr rfl)
    exact h'.1 s k hk hs _ _ ((hy k hkl' a).mp ha) ((hh k hkl' b).mp hb)
  · intro n hn hN
    obtain ⟨_,_,_,h',_⟩ := happ n hn
    obtain ⟨m,k,hnm,hk,_⟩ := h'.2 n hn hN
    obtain ⟨_,hm,hm'⟩ := hw.1.2 _ hn
    obtain rfl := hnm.unique hm'
    obtain ⟨s,hray,hsk⟩ := hk
    have hkw := H.index.1.value (H.indexDomain.domain hsk) hsk
    obtain ⟨l,hl,hml,hkl⟩ := hw.bound_step hm hkw
    obtain ⟨_,_,_,h'',_,hx,hy⟩ := happ l hl
    obtain ⟨m',k',hnm',hk',hle⟩ := h''.2 n hn hN
    obtain rfl := hnm.unique hnm'
    have hk : groundLabelMark d r m k := by
      exact ⟨s,hray,hsk⟩
    obtain rfl := hk.unique H hk'
    exact ⟨m,k,hnm,hk,fun i hi a b ha hb =>
      hle i hi a b ((hx i (hml _ hi) a).mp ha) ((hy k hkl b).mp hb)⟩

end Michael.Internal
