module

public import Michael.Ultra.GroundSpecOpen

/-! # Coding the finite specifications by positive integers -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w C R N l P E k : M}

def groundSpecNumber (E R N l P k : M) : Prop :=
  ∃ s t p i, pairCode s R N ∧ pairCode t l P ∧ pairCode p s t ∧
    graphAt E p i ∧ isSuccessor i k

def groundSpecNumberF (E R N l P k : Fin n) : Code n :=
  let z := fun x : Fin n => x.castSucc.castSucc.castSucc.castSucc
  let s := (Fin.last n).castSucc.castSucc.castSucc
  let t := (Fin.last (n+1)).castSucc.castSucc
  let p := (Fin.last (n+2)).castSucc
  let i := Fin.last (n+3)
  exQ (exQ (exQ (exQ (pairCodeF s (z R) (z N) ⊓
    (pairCodeF t (z l) (z P) ⊓ (pairCodeF p s t ⊓
      (graphAtF (z E) p i ⊓ isSuccessorF i (z k))))))))

theorem realize_groundSpecNumber (E R N l P k : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundSpecNumberF E R N l P k).Realize e z ↔
      groundSpecNumber (z E) (z R) (z N) (z l) (z P) (z k) := by
  simp only [groundSpecNumberF,groundSpecNumber,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_graphAt,realize_isSuccessor,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundSpecSolvedF (Ω w C R N l P b D : Fin n) : Code n :=
  let z := fun x : Fin n => x.castSucc.castSucc
  let z' := fun x : Fin n => (z x).castSucc
  let q := (Fin.last n).castSucc
  let G := Fin.last (n+1)
  let e := Fin.last (n+2)
  allQ (allQ (impQ (groundUltraDemandF (z w) (z C) (z R) (z N) (z l) q G)
    (impQ (groundRequestWordsF (z l) G (z P))
      (exQ (belongsF e (z' D) ⊓ groundUltraSolvedF (z' Ω) (z' w) (z' b)
        (z' R) (z' N) (z' l) q.castSucc G.castSucc e)))))

theorem realize_groundSpecSolved (Ω w C R N l P b D : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundSpecSolvedF Ω w C R N l P b D).Realize e z ↔
      groundSpecSolved (z Ω) (z w) (z C) (z R) (z N) (z l) (z P) (z b) (z D) := by
  simp only [groundSpecSolvedF,groundSpecSolved,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_groundUltraDemand,realize_groundRequestWords,realize_belongs,
    realize_groundUltraSolved,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundProduct.countable_of_countable {A B X : M} (h : groundProduct X A B)
    (hw : omegaSet w) (ha : Internal.embeds A w) (hb : Internal.embeds B w) : Internal.embeds X w := by
  obtain ⟨W,hW,_⟩ := ground_product w w
  exact (h.embeds hW ha hb).trans (embeds_pairs_omega hw (fun p hp => (hW p).mp hp))

theorem groundSpecNumber.unique {X R' N' l' P' : M}
    (h : groundSpecNumber E R N l P k) (hw : omegaSet w) (he : injectiveGraph E X w)
    (h' : groundSpecNumber E R' N' l' P' k) : R = R' ∧ N = N' ∧ l = l' ∧ P = P' := by
  obtain ⟨s,t,p,i,hs,ht,hp,hi,hik⟩ := h
  obtain ⟨s',t',p',j,hs',ht',hp',hj,hjk⟩ := h'
  have hf : functionOn E X := ⟨w,he.1⟩
  obtain rfl := isSuccessor.injective (hw.member_ordinal (he.1.value (hf.domain hi) hi))
    (hw.member_ordinal (he.1.value (hf.domain hj) hj)) hik hjk
  obtain rfl := he.2 _ _ _ ⟨hi,hj⟩
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact ⟨(hs.inj hs').1,(hs.inj hs').2,ht.inj ht'⟩

theorem ground_spec_numbers (hw : omegaSet w) (hc : embeds C w) :
    ∃ X E, injectiveGraph E X w ∧ ∀ R N l q G, groundUltraDemand w C R N l q G →
      ∃ P k, groundRequestWords l G P ∧ belongs k w ∧ groundSpecNumber E R N l P k := by
  obtain ⟨T,hT,_⟩ := ground_sequences w hw
  obtain ⟨U,hU,_⟩ := ground_finite_subsets C w
  obtain ⟨V,hV,_⟩ := ground_finite_subsets T w
  obtain ⟨A,hA,_⟩ := ground_product U w
  obtain ⟨B,hB,_⟩ := ground_product w V
  obtain ⟨X,hX,_⟩ := ground_product A B
  have hac := hA.countable_of_countable hw (hU.countable hw hc) (embeds.refl w)
  have hbc := hB.countable_of_countable hw (embeds.refl w)
    (hV.countable hw (hT.countable hw (embeds.refl w)))
  obtain ⟨E,hE⟩ := hX.countable_of_countable hw hac hbc
  refine ⟨X,E,hE,?_⟩
  rintro R N l q G ⟨hR,hRC,hn,hl,_,hG,_,hreq⟩
  obtain ⟨P,hP,hPT,hPf⟩ := ground_request_words hw hl hG hreq hT
  obtain ⟨s,hs⟩ := pairCode_exists R N
  obtain ⟨t,ht⟩ := pairCode_exists l P
  obtain ⟨p,hp⟩ := pairCode_exists s t
  have hsa := (hA s).mpr ⟨R,(hU R).mpr ⟨hRC,hR⟩,N,hn,hs⟩
  have htb := (hB t).mpr ⟨l,hl,P,(hV P).mpr ⟨hPT,hPf⟩,ht⟩
  obtain ⟨i,hi,hpi,_⟩ := hE.1.2 p ((hX p).mpr ⟨s,hsa,t,htb,hp⟩)
  obtain ⟨k,hk,hik⟩ := hw.1.2 i hi
  exact ⟨P,k,hP,hk,s,t,p,i,hs,ht,hp,hpi,hik⟩

end Michael.Internal
