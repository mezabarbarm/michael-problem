module

public import Michael.Forcing.GroundLottery
public import Michael.Forcing.GroundClosedSets

/-!
# Properness of lotteries with two possible component orders

The index set is unrestricted. For a fixed tag, a dense subset of
the lottery is traced to a dense subset of the indicated component.
Pairing and taking sections transport the master property.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R D S w A U E I F Q Z m i x p : M}

def groundLotteryTrace (i D E : M) : Prop :=
  ∀ x, belongs x E ↔ graphAt D i x

def groundLotteryTraceF (i D E : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) E.castSucc)
    (graphAtF D.castSucc i.castSucc (Fin.last n)))

theorem realize_groundLotteryTrace (i D E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLotteryTraceF i D E).Realize e v ↔ groundLotteryTrace (v i) (v D) (v E) := by
  simp only [groundLotteryTraceF,groundLotteryTrace,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundClosedSets.lottery_trace (hw : omegaSet w) (A : M) :
    groundClosedSets w A (fun U => ∀ i, belongs i U → ∀ D, belongs D U →
      ∀ E, belongs E A → groundLotteryTrace i D E → belongs E U) :=
  groundClosedSets.binary hw A (groundLotteryTraceF 0 1 2) (default : Fin 0 → M)
    groundLotteryTrace (fun _ _ _ => realize_groundLotteryTrace _ _ _ _ _)
    (fun _ _ _ _ e f => extensionality fun x => (e x).trans (f x).symm)

theorem groundLottery.trace_dense (h : groundLottery I F Q Z m) (hi : graphAt F i P)
    (hr : groundInclusionOrder P R) (hd : groundDense Q Z D) :
    ∃ E, groundLotteryTrace i D E ∧ groundDense P R E := by
  obtain ⟨E,he⟩ := ground_separate P (graphAtF 0 1 2) ![D,i]
  simp only [realize_graphAt] at he
  have hE : groundLotteryTrace i D E := by
    intro x
    rw [he]
    refine ⟨And.right,fun g => ⟨?_,g⟩⟩
    obtain ⟨p,hp,e⟩ := g
    exact h.payload (hd.1 _ hp) e hi
  refine ⟨E,hE,fun x hx => ((he x).mp hx).1,fun x hx => ?_⟩
  obtain ⟨p,hp⟩ := pairCode_exists i x
  obtain ⟨q,hq,hqp⟩ := hd.2 p (h.pair_mem (h.1.domain hi) hi hx hp)
  obtain ⟨y,hy,hyx⟩ := ((h.2.2.2 q p).mp hqp).2.2.below hp
  exact ⟨y,(hE y).mpr ⟨q,hq,hy⟩,(hr.at_iff _ _).mpr ⟨h.payload (hd.1 _ hq) hy hi,hx,hyx⟩⟩

theorem groundLottery.master (h : groundLottery I F Q Z m) (hi : graphAt F i P)
    (hr : groundInclusionOrder P R) (hp : groundParameters P R A) (hq : isSubset Q A)
    (hpair : ∀ a, belongs a U → ∀ b, belongs b U →
      ∀ c, belongs c A → pairCode c a b → belongs c U)
    (htrace : ∀ a, belongs a U → ∀ B, belongs B U →
      ∀ E, belongs E A → groundLotteryTrace a B E → belongs E U)
    (hiU : belongs i U) (hx : belongs x P) (e : pairCode p i x)
    (hm : ∃ y, graphAt R y x ∧ groundMasterOn P R U y) :
    ∃ q, graphAt Z q p ∧ groundMasterOn Q Z U q := by
  obtain ⟨y,hy,hm⟩ := hm
  obtain ⟨hyP,_,hyx⟩ := (hr.at_iff _ _).mp hy
  obtain ⟨q,eq⟩ := pairCode_exists i y
  have hiI := h.1.domain hi
  have hpQ := h.pair_mem hiI hi hx e
  have hqQ := h.pair_mem hiI hi hyP eq
  refine ⟨q,(h.pair_iff hqQ hpQ eq e).mpr ⟨rfl,hyx⟩,?_⟩
  intro B hb hd r hrq
  obtain ⟨E,he,hde⟩ := h.trace_dense hi hr hd
  have heU := htrace i hiU B hb E (hp.2 E hde) he
  obtain ⟨hrQ,_,hrq'⟩ := (h.2.2.2 r q).mp hrq
  obtain ⟨z,hz,hzy⟩ := hrq'.below eq
  have hzP := h.payload hrQ hz hi
  obtain ⟨d,hdU,hdE,s,hsz,hsd⟩ := hm E heU hde z ((hr.at_iff _ _).mpr ⟨hzP,hyP,hzy⟩)
  obtain ⟨t,htB,ht⟩ := (he d).mp hdE
  have htQ := hd.1 t htB
  have htU := hpair i hiU d hdU t (hq t htQ) ht
  obtain ⟨a,ha⟩ := pairCode_exists i s
  obtain ⟨hsP,_,hs⟩ := (hr.at_iff _ _).mp hsz
  have haQ := h.pair_mem hiI hi hsP ha
  exact ⟨t,htU,htB,a,(h.pair_iff haQ hrQ ha hz).mpr ⟨rfl,hs⟩,
    (h.pair_iff haQ htQ ha ht).mpr ⟨rfl,((hr.at_iff _ _).mp hsd).2.2⟩⟩

/-- Any number of tags can be used. Their carriers must be chosen
from the two given orders by inclusion. -/
theorem groundLottery.proper (h : groundLottery I F Q Z m) (hw : omegaSet w)
    (hr : groundInclusionOrder P R) (hs : groundInclusionOrder D S)
    (hp : groundProper P R w) (hd : groundProper D S w)
    (hf : ∀ i B, graphAt F i B → B = P ∨ B = D)
    (h0 : ∃ i B x, graphAt F i B ∧ belongs x B) : groundProper Q Z w := by
  obtain ⟨A₁,F₁,hA₁,hF₁,hP⟩ := hp
  obtain ⟨A₂,F₂,hA₂,hF₂,hD⟩ := hd
  obtain ⟨A₃,hA₃,_⟩ := ground_parameters Q Z
  obtain ⟨A₄,hA₄⟩ := ground_union₂ A₁ A₂
  obtain ⟨A₅,hA₅⟩ := ground_union₂ A₃ I
  obtain ⟨A,hA⟩ := ground_union₂ A₄ A₅
  have h₁ : isSubset A₁ A := fun _ a => (hA _).mpr (.inl ((hA₄ _).mpr (.inl a)))
  have h₂ : isSubset A₂ A := fun _ a => (hA _).mpr (.inl ((hA₄ _).mpr (.inr a)))
  have h₃ : isSubset A₃ A := fun _ a => (hA _).mpr (.inr ((hA₅ _).mpr (.inl a)))
  have hI : isSubset I A := fun _ a => (hA _).mpr (.inr ((hA₅ _).mpr (.inr a)))
  have hPA : groundParameters P R A := ⟨fun _ a => h₁ _ (hA₁.1 _ a),fun _ a => h₁ _ (hA₁.2 _ a)⟩
  have hDA : groundParameters D S A := ⟨fun _ a => h₂ _ (hA₂.1 _ a),fun _ a => h₂ _ (hA₂.2 _ a)⟩
  have hQA : groundParameters Q Z A := ⟨fun _ a => h₃ _ (hA₃.1 _ a),fun _ a => h₃ _ (hA₃.2 _ a)⟩
  obtain ⟨i₀,B₀,x₀,hi₀,hx₀⟩ := h0
  obtain ⟨p₀,ep₀⟩ := pairCode_exists i₀ x₀
  have hp₀ := h.pair_mem (h.1.domain hi₀) hi₀ hx₀ ep₀
  have hcl := (hP.enlarge hw hA₁ hF₁ h₁).and hw ((hD.enlarge hw hA₂ hF₂ h₂).and hw
    ((groundClosedSets.pair hw A).and hw ((groundClosedSets.unpair hw A).and hw
      ((groundClosedSets.lottery_trace hw A).and hw
        (groundClosedSets.constant hw (hQA.1 _ hp₀))))))
  obtain ⟨G,hg,he⟩ := hcl
  refine ⟨A,G,hQA,hg,?_⟩
  intro U hu hc ho
  obtain ⟨hpu,hdu,hpair,hunpair,htrace,hconst⟩ := he U hu hc ho
  have aux : ∀ i B x p, graphAt F i B → belongs x B → pairCode p i x → belongs p U →
      ∃ q, graphAt Z q p ∧ groundMasterOn Q Z U q := by
    intro i B x p hi hx e hpU
    have hiA := hI _ (h.1.domain hi)
    rcases hf _ _ hi with rfl|rfl
    · obtain ⟨hiU,hxU⟩ := hunpair p hpU _ _ hiA (hPA.1 _ hx) e
      exact h.master hi hr hPA hQA.1 hpair htrace hiU hx e (hpu x hx hxU)
    · obtain ⟨hiU,hxU⟩ := hunpair p hpU _ _ hiA (hDA.1 _ hx) e
      exact h.master hi hs hDA hQA.1 hpair htrace hiU hx e (hdu x hx hxU)
  intro p hp hpU
  rcases (h.mem_iff p).mp hp with ⟨i,_,B,x,hi,hx,e⟩|rfl
  · exact aux i B x p hi hx e hpU
  · obtain ⟨q,hq,hm⟩ := aux _ _ _ _ hi₀ hx₀ ep₀ (hconst _ hpU)
    exact ⟨q,h.order.2.2.2.2 _ (h.order.2.1 _ _ hq).1,hm⟩

end Michael.Internal
