module

public import Michael.Forcing.GroundNameFamilyBounds
public import Michael.Forcing.GroundLocalizedNameFamilies
public import Michael.Forcing.GroundClosureAbove

/-! # Internal records of localized inputs and bounded ordinal outputs -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBitNameFamily (P t X Y N : M) : Prop :=
  functionOn N Y ∧ ∀ V x, graphAt N V x → groundBitName P t X V x

def groundBitNameFamilyF (P t X Y N : Fin n) : Code n :=
  functionOnF N Y ⊓ allQ (allQ (impQ
    (graphAtF N.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundBitNameF P.castSucc.castSucc t.castSucc.castSucc X.castSucc.castSucc
      (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundBitNameFamily (P t X Y N : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitNameFamilyF P t X Y N).Realize e v ↔
      groundBitNameFamily (v P) (v t) (v X) (v Y) (v N) := by
  simp only [groundBitNameFamilyF,groundBitNameFamily,allQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_functionOn,realize_graphAt,realize_groundBitName,Fin.snoc_last,Fin.snoc_castSucc]

def groundRankPacket (a N O A D b β : M) : Prop :=
  ∃ u v z, pairCode u N A ∧ pairCode v O D ∧ pairCode z b β ∧ groundTriple a u v z

def groundRankPacketF (a N O A D b β : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc
  let u := (Fin.last n).castSucc.castSucc
  let v := (Fin.last (n+1)).castSucc
  let z := Fin.last (n+2)
  exQ (exQ (exQ (pairCodeF u (l N) (l A) ⊓
    (pairCodeF v (l O) (l D) ⊓ (pairCodeF z (l b) (l β) ⊓ groundTripleF (l a) u v z)))))

theorem realize_groundRankPacket (a N O A D b β : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankPacketF a N O A D b β).Realize e v ↔
      groundRankPacket (v a) (v N) (v O) (v A) (v D) (v b) (v β) := by
  simp only [groundRankPacketF,groundRankPacket,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_groundTriple,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRankNameStage (P R t X κ k r Y a : M) : Prop :=
  ∃ N O A D b β, groundBitNameFamily P t X Y N ∧
    groundBoundedNameFamily P R t k r Y N O ∧
    belongs b κ ∧ groundNameFamilyBound P R t b Y O ∧
    belongs β κ ∧ belongs b β ∧
    groundLocalizedNameFamily P R t X β Y N A ∧
    groundLocalizedNameFamily P R t b β Y O D ∧ groundRankPacket a N O A D b β

def groundRankNameStageF (P R t X κ k r Y a : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let N := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
  let O := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let A := (Fin.last (n+2)).castSucc.castSucc.castSucc
  let D := (Fin.last (n+3)).castSucc.castSucc
  let b := (Fin.last (n+4)).castSucc
  let β := Fin.last (n+5)
  exQ (exQ (exQ (exQ (exQ (exQ
    (groundBitNameFamilyF (l P) (l t) (l X) (l Y) N ⊓
    (groundBoundedNameFamilyF (l P) (l R) (l t) (l k) (l r) (l Y) N O ⊓
    (belongsF b (l κ) ⊓ (groundNameFamilyBoundF (l P) (l R) (l t) b (l Y) O ⊓
    (belongsF β (l κ) ⊓ (belongsF b β ⊓
    (groundLocalizedNameFamilyF (l P) (l R) (l t) (l X) β (l Y) N A ⊓
    (groundLocalizedNameFamilyF (l P) (l R) (l t) b β (l Y) O D ⊓
      groundRankPacketF (l a) N O A D b β)))))))))))))

theorem realize_groundRankNameStage (P R t X κ k r Y a : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundRankNameStageF P R t X κ k r Y a).Realize e v ↔
      groundRankNameStage (v P) (v R) (v t) (v X) (v κ) (v k) (v r) (v Y) (v a) := by
  simp only [groundRankNameStageF,groundRankNameStage,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundBitNameFamily,realize_groundBoundedNameFamily,
    realize_belongs,realize_groundNameFamilyBound,realize_groundLocalizedNameFamily,
    realize_groundRankPacket,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t X κ K w W I C T Y : M}

theorem ground_rank_packet (N O A D b β : M) : ∃ a, groundRankPacket a N O A D b β := by
  obtain ⟨u,hu⟩ := pairCode_exists N A
  obtain ⟨v,hv⟩ := pairCode_exists O D
  obtain ⟨z,hz⟩ := pairCode_exists b β
  obtain ⟨q,hq⟩ := pairCode_exists u v
  obtain ⟨a,ha⟩ := pairCode_exists q z
  exact ⟨a,u,v,z,hu,hv,hz,q,hq,ha⟩

theorem groundIndexSystem.rank_name_stage [Countable M]
    (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (hX : embeds X K) (hY : embeds Y K)
    (hv : ∀ V, belongs V Y → groundBits P R X V) (r : GroundName P) :
    ∃ a, groundRankNameStage P R t X κ (ho.check κ).val r.val Y a := by
  obtain ⟨N,hN,hNe⟩ := ho.bit_names hv
  have hn (V x : M) (hx : graphAt N V x) : groundName P x := (hNe V x hx).1
  obtain ⟨O,hO⟩ := ho.bounded_name_family ⟨K,h.second.above h.first.cardinal.1⟩ r hN hn
  obtain ⟨b,hb,hOb⟩ := hO.bound ho hn h.second h.size hY hc
  obtain ⟨A,i,hi,hA⟩ := h.localized_name_family ht hh hr ho hc hX hY hN
  obtain ⟨D,j,hj,hD⟩ := h.localized_name_family ht hh hr ho hc (h.second.small b hb) hY hO.1
  obtain ⟨c,hc',hic,hjc⟩ := h.second.pair_bound h.size hi hj
  obtain ⟨β,hβ,hcβ,hbβ⟩ := h.second.pair_bound h.size hc' hb
  have hβo := h.second.cardinal.1.member hβ
  have hiβ : isSubset i β := hβo.1 i (hβo.1 c hcβ i hic)
  have hjβ : isSubset j β := hβo.1 j (hβo.1 c hcβ j hjc)
  obtain ⟨a,ha⟩ := ground_rank_packet N O A D b β
  exact ⟨a,N,O,A,D,b,β,⟨hN,hNe⟩,hO,hb,hOb,hβ,hbβ,hA.mono hiβ,hD.mono hjβ,ha⟩

theorem groundIndexSystem.rank_name_stages [Countable M]
    {E : M} (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (hX : embeds X K) (hE : functionOn E κ)
    (he : ∀ i Y, graphAt E i Y → embeds Y K ∧ ∀ V, belongs V Y → groundBits P R X V)
    (r : GroundName P) :
    ∃ F, functionOn F κ ∧ ∀ i a, graphAt F i a →
      ∃ Y, graphAt E i Y ∧ groundRankNameStage P R t X κ (ho.check κ).val r.val Y a := by
  obtain ⟨F,hF,hFe⟩ := ground_uniformize κ
    (exQ (graphAtF 7 8 10 ⊓ groundRankNameStageF 0 1 2 3 4 5 6 10 9))
    ![P,R,t,X,κ,(ho.check κ).val,r.val,E] (by
      intro i hi
      obtain ⟨Y,hiY,_⟩ := hE.entry hi
      obtain ⟨a,ha⟩ := h.rank_name_stage ht hh hr ho hc hX (he i Y hiY).1 (he i Y hiY).2 r
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundRankNameStage]
      exact ⟨a,Y,hiY,ha⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundRankNameStage] at hFe
  exact ⟨F,hF,hFe⟩

end Michael.Internal
