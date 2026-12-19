module

public import Michael.Forcing.GroundPairingRows

/-! # Injectivity of the internal codes of pairs -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPairInjectiveAt (E w i : M) : Prop :=
  ∀ a b j z, belongs a w → belongs b w → belongs j w →
    groundPairValue E a i z → groundPairValue E b j z → a = b ∧ i = j

def groundPairInjectiveAtF (E w i : Fin n) : Code n :=
  let a := (Fin.last n).castSucc.castSucc.castSucc
  let b := (Fin.last (n+1)).castSucc.castSucc
  let j := (Fin.last (n+2)).castSucc
  let z := Fin.last (n+3)
  let E' := E.castSucc.castSucc.castSucc.castSucc
  let w' := w.castSucc.castSucc.castSucc.castSucc
  let i' := i.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (allQ (allQ (impQ
    (belongsF a w' ⊓ (belongsF b w' ⊓ (belongsF j w' ⊓
      (groundPairValueF E' a i' z ⊓ groundPairValueF E' b j z))))
    (sameF a b ⊓ sameF i' j)))))

theorem realize_groundPairInjectiveAt (E w i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPairInjectiveAtF E w i).Realize e v ↔ groundPairInjectiveAt (v E) (v w) (v i) := by
  simp only [groundPairInjectiveAtF,groundPairInjectiveAt,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_groundPairValue,realize_same,Fin.snoc_last,Fin.snoc_castSucc,
    and_imp]

variable [M ⊨ ZFC.theory] {w d E a b i j z : M}

theorem groundPairFamily.injective_at (hw : omegaSet w) (hd : groundDoubling w d)
    (hE : groundPairFamily w d E) (hi : belongs i w) : groundPairInjectiveAt E w i := by
  have h := ground_omega_induction hw (groundPairInjectiveAtF 0 1 2) ![E,w]
  simp only [realize_groundPairInjectiveAt] at h
  apply h _ _ i hi
  · intro i he a b j z ha hb hj hia hjb
    obtain ⟨x,hax,hxz⟩ := hE.value_zero hia he
    rcases hw.zero_or_successor hj with hj0 | ⟨k,hk,hkj⟩
    · obtain ⟨y,hby,hyz⟩ := hE.value_zero hjb hj0
      have hexy := hxz.injective (hw.member_ordinal (hd.1.value ha hax))
        (hw.member_ordinal (hd.1.value hb hby)) hyz
      subst y
      exact ⟨(hd.injective hw).2 a b x ⟨hax,hby⟩,he.unique hj0⟩
    · obtain ⟨y,hbky,hyz⟩ := hE.value_successor hw hj hkj hjb
      exact (hd.even_ne_odd hw (hE.value_mem hbky) ha hyz hax hxz rfl).elim
  · intro i hi ih k hki a b j z ha hb hj hka hjb
    obtain ⟨k',hk',hki'⟩ := hw.1.2 i hi
    have hkw : belongs k w := (hki'.unique hki) ▸ hk'
    obtain ⟨x,haix,hxz⟩ := hE.value_successor hw hkw hki hka
    rcases hw.zero_or_successor hj with hj0 | ⟨l,hl,hlj⟩
    · obtain ⟨y,hby,hyz⟩ := hE.value_zero hjb hj0
      exact (hd.even_ne_odd hw (hE.value_mem haix) hb hxz hby hyz rfl).elim
    · obtain ⟨y,hbly,hyz⟩ := hE.value_successor hw hj hlj hjb
      obtain rfl := (hd.injective hw).2 x y z ⟨hxz,hyz⟩
      obtain ⟨hab,hil⟩ := ih a b l x ha hb hl haix hbly
      subst l
      exact ⟨hab,hki.unique hlj⟩

theorem groundPairFamily.injective (hw : omegaSet w) (hd : groundDoubling w d)
    (hE : groundPairFamily w d E) (ha : belongs a w) (hb : belongs b w)
    (hi : belongs i w) (hj : belongs j w)
    (h₁ : groundPairValue E a i z) (h₂ : groundPairValue E b j z) : a = b ∧ i = j :=
  hE.injective_at hw hd hi a b j z ha hb hj h₁ h₂

def groundPairCode (E p z : M) : Prop :=
  ∃ a i, pairCode p a i ∧ groundPairValue E a i z

def groundPairCodeF (E p z : Fin n) : Code n :=
  exQ (exQ (pairCodeF p.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
    groundPairValueF E.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
      z.castSucc.castSucc))

omit [M ⊨ ZFC.theory] in
theorem realize_groundPairCode (E p z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPairCodeF E p z).Realize e v ↔ groundPairCode (v E) (v p) (v z) := by
  simp only [groundPairCodeF,groundPairCode,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_groundPairValue,
    Fin.snoc_last,Fin.snoc_castSucc]

/-- The domain need only contain pairs of members of the ground's ω. -/
theorem embeds_pairs_omega {D : M} (hw : omegaSet w)
    (hD : ∀ p, belongs p D → ∃ a, belongs a w ∧ ∃ i, belongs i w ∧ pairCode p a i) :
    embeds D w := by
  obtain ⟨d,hd⟩ := ground_doubling hw
  obtain ⟨E,hE⟩ := ground_pair_family hw hd
  refine ground_injection D w (groundPairCodeF 0 1 2) ![E] (groundPairCode E)
    (fun _ _ => realize_groundPairCode _ _ _ _ _) ?_
    (fun _ _ _ h => by obtain ⟨_,_,_,hv⟩ := h; exact hE.value_mem hv) ?_
  · intro p hp
    obtain ⟨a,ha,i,hi,hp⟩ := hD p hp
    obtain ⟨z,hz,hu⟩ := hE.value_existsUnique ha hi
    refine ⟨z,⟨a,i,hp,hz⟩,?_⟩
    rintro z' ⟨b,j,hp',hz'⟩
    obtain ⟨rfl,rfl⟩ := hp'.inj hp
    exact hu z' hz'
  · intro p hp q hq z hpz hqz
    obtain ⟨a,ha,i,hi,hpa⟩ := hD p hp
    obtain ⟨b,hb,j,hj,hqb⟩ := hD q hq
    obtain ⟨a',i',hpa',hpz⟩ := hpz
    obtain ⟨b',j',hqb',hqz⟩ := hqz
    obtain ⟨rfl,rfl⟩ := hpa'.inj hpa
    obtain ⟨rfl,rfl⟩ := hqb'.inj hqb
    obtain ⟨rfl,rfl⟩ := hE.injective hw hd ha hb hi hj hpz hqz
    exact hpa.unique hqb

end Michael.Internal
