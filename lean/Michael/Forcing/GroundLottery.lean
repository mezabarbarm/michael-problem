module

public import Michael.Forcing.GroundLotterySize
public import Michael.Forcing.GroundInclusionOrder
public import Michael.Forcing.GroundHistories
public import Michael.Iteration.Iterand

/-!
# Lottery sums of inclusions inside the ground structure

The greatest condition is the empty set. Each other condition is a
Kuratowski pair consisting of an index and a condition in the fiber.
The comparisons are inclusions in a common fiber.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {I F Q Z m K i j A x y p q : M}

def groundLotteryLE (p q : M) : Prop :=
  isEmptySet q ∨ ∃ i x y, pairCode p i x ∧ pairCode q i y ∧ isSubset x y

def groundLotteryLEF (p q : Fin n) : Code n :=
  let i := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  isEmptySetF q ⊔ exQ (exQ (exQ (pairCodeF p.castSucc.castSucc.castSucc i x ⊓
    (pairCodeF q.castSucc.castSucc.castSucc i y ⊓ isSubsetF x y))))

theorem realize_groundLotteryLE (p q : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLotteryLEF p q).Realize e v ↔ groundLotteryLE (v p) (v q) := by
  simp only [groundLotteryLEF,groundLotteryLE,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_isEmptySet,realize_pairCode,
    realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundLottery (I F Q Z m : M) : Prop :=
  functionOn F I ∧ isEmptySet m ∧
    (∃ S, groundSigma S I F ∧ ∀ p, belongs p Q ↔ belongs p S ∨ p = m) ∧
    ∀ p q, graphAt Z p q ↔ belongs p Q ∧ belongs q Q ∧ groundLotteryLE p q

def groundLotteryF (I F Q Z m : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let p := (Fin.last n).castSucc
  let q := Fin.last (n+1)
  functionOnF F I ⊓ (isEmptySetF m ⊓
    (exQ (groundSigmaF (Fin.last n) I.castSucc F.castSucc ⊓
      allQ (iffQ (belongsF q (l Q)) (belongsF q p ⊔ sameF q (l m)))) ⊓
      allQ (allQ (iffQ (graphAtF (l Z) p q)
        (belongsF p (l Q) ⊓ (belongsF q (l Q) ⊓ groundLotteryLEF p q))))))

theorem realize_groundLottery (I F Q Z m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLotteryF I F Q Z m).Realize e v ↔
      groundLottery (v I) (v F) (v Q) (v Z) (v m) := by
  simp only [groundLotteryF,groundLottery,exQ,allQ,iffQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_isEmptySet,realize_groundSigma,realize_functionOn,
    realize_belongs,realize_same,realize_graphAt,realize_groundLotteryLE,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_lottery (hf : functionOn F I) (hm : isEmptySet m) :
    ∃ Q Z, groundLottery I F Q Z m := by
  obtain ⟨S,hs,_⟩ := ground_sigma hf
  obtain ⟨E,he⟩ := doubleton_exists m m
  obtain ⟨Q,hq⟩ := ground_union₂ S E
  obtain ⟨Z,hz⟩ := ground_graph Q Q (groundLotteryLEF 0 1) (default : Fin 0 → M)
  simp only [realize_groundLotteryLE] at hz
  refine ⟨Q,Z,hf,hm,⟨S,hs,fun p => (hq p).trans
    (or_congr Iff.rfl (singleton_iff.mpr he p))⟩,fun p q => ?_⟩
  constructor
  · rintro ⟨a,ha,hpair⟩
    obtain ⟨_,hp,_,hq,hpq,hpair'⟩ := (hz a).mp ha
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact ⟨hp,hq,hpq⟩
  · rintro ⟨hp,hq,hpq⟩
    obtain ⟨a,ha⟩ := pairCode_exists p q
    exact ⟨a,(hz a).mpr ⟨p,hp,q,hq,hpq,ha⟩,ha⟩

theorem pairCode.nonempty (hp : pairCode p i x) : ¬isEmptySet p := by
  obtain ⟨z,hz⟩ := doubleton_exists i x
  exact fun h => h z ((hp z).mpr (.inr hz))

omit [M ⊨ ZFC.theory] in
theorem groundLottery.mem_iff (h : groundLottery I F Q Z m) (p : M) :
    belongs p Q ↔ (∃ i, belongs i I ∧ ∃ A x, graphAt F i A ∧ belongs x A ∧ pairCode p i x) ∨
      p = m := by
  obtain ⟨S,hs,hq⟩ := h.2.2.1
  exact (hq p).trans (or_congr (hs p) Iff.rfl)

omit [M ⊨ ZFC.theory] in
theorem groundLottery.pair_mem (h : groundLottery I F Q Z m)
    (hi : belongs i I) (ha : graphAt F i A) (hx : belongs x A) (hp : pairCode p i x) :
    belongs p Q :=
  (h.mem_iff p).mpr (.inl ⟨i,hi,A,x,ha,hx,hp⟩)

theorem groundLotteryLE.below (h : groundLotteryLE p q) (hq : pairCode q i y) :
    ∃ x, pairCode p i x ∧ isSubset x y := by
  obtain ⟨j,x,z,hp,hq',hs⟩ := h.resolve_left hq.nonempty
  obtain ⟨rfl,rfl⟩ := hq.inj hq'
  exact ⟨x,hp,hs⟩

theorem groundLottery.pair_iff (h : groundLottery I F Q Z m)
    (hP : belongs p Q) (hQ : belongs q Q) (hp : pairCode p i x) (hq : pairCode q j y) :
    graphAt Z p q ↔ i = j ∧ isSubset x y := by
  constructor
  · intro hpq
    obtain ⟨z,hz,hzy⟩ := ((h.2.2.2 p q).mp hpq).2.2.below hq
    obtain ⟨rfl,rfl⟩ := hp.inj hz
    exact ⟨rfl,hzy⟩
  · rintro ⟨rfl,hxy⟩
    exact (h.2.2.2 p q).mpr ⟨hP,hQ,.inr ⟨i,x,y,hp,hq,hxy⟩⟩

theorem groundLottery.order (h : groundLottery I F Q Z m) : forcingOrder Q Z m := by
  have hm := (h.mem_iff m).mpr (.inr rfl)
  refine ⟨fun p hp => ?_,fun p q hpq => ?_,fun p q r hpq hqr => ?_,hm,
    fun p hp => (h.2.2.2 p m).mpr ⟨hp,hm,.inl h.2.1⟩⟩
  · refine (h.2.2.2 p p).mpr ⟨hp,hp,?_⟩
    rcases (h.mem_iff p).mp hp with ⟨i,_,_,x,_,_,hpx⟩|rfl
    · exact .inr ⟨i,x,x,hpx,hpx,fun _ => id⟩
    · exact .inl h.2.1
  · obtain ⟨hp,hq,_⟩ := (h.2.2.2 p q).mp hpq
    exact ⟨hp,hq⟩
  · obtain ⟨hp,_,hpq⟩ := (h.2.2.2 p q).mp hpq
    obtain ⟨_,hr,hqr⟩ := (h.2.2.2 q r).mp hqr
    refine (h.2.2.2 p r).mpr ⟨hp,hr,?_⟩
    rcases hqr with hr|⟨i,y,z,hy,hz,hyz⟩
    · exact .inl hr
    obtain ⟨x,hx,hxy⟩ := hpq.below hy
    exact .inr ⟨i,x,z,hx,hz,fun a ha => hyz a (hxy a ha)⟩

theorem groundLottery.small (h : groundLottery I F Q Z m)
    (hk : groundIndexSize K) (hi : embeds I K)
    (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A K) : embeds Q K := by
  obtain ⟨S,hs,hq⟩ := h.2.2.1
  exact hk.adjoin (x := m) (hk.sigma hi h.1 hc hs) (fun p hp => (hq p).mp hp)


theorem groundLottery.payload (h : groundLottery I F Q Z m)
    (hP : belongs p Q) (hp : pairCode p i x) (ha : graphAt F i A) : belongs x A := by
  rcases (h.mem_iff p).mp hP with ⟨j,_,B,y,hb,hy,hpair⟩ | rfl
  · obtain ⟨rfl,rfl⟩ := hp.inj hpair
    exact h.1.single hb ha ▸ hy
  · exact (hp.nonempty h.2.1).elim

theorem groundLottery.separative (h : groundLottery I F Q Z m)
    (hi : ∀ i, belongs i I → ∃ j, belongs j I ∧ j ≠ i)
    (hc : ∀ i, belongs i I → ∃ A R t, graphAt F i A ∧ groundInclusionOrder A R ∧
      forcingOrder A R t ∧ separativeOn A R) : separativeOn Q Z := by
  intro p q hp hq hn
  have incompatible {p i x q j y : M} (hp : pairCode p i x) (hq : pairCode q j y)
      (hne : i ≠ j) (r : M) (_ : belongs r Q) (hrp : graphAt Z r p)
      (hrq : graphAt Z r q) : False := by
    obtain ⟨_,ha,_⟩ := ((h.2.2.2 r p).mp hrp).2.2.below hp
    obtain ⟨_,hb,_⟩ := ((h.2.2.2 r q).mp hrq).2.2.below hq
    exact hne (ha.inj hb).1
  rcases (h.mem_iff q).mp hq with ⟨j,hj,B,y,_,_,hqy⟩|rfl
  · rcases (h.mem_iff p).mp hp with ⟨i,hi',A,x,_,_,hpx⟩|rfl
    · by_cases he : i = j
      · subst j
        obtain ⟨D,R,t,hd,hr,ho,hs⟩ := hc i hi'
        have hx := h.payload hp hpx hd
        have hy := h.payload hq hqy hd
        obtain ⟨z,hz,hzx,hsep⟩ := hs x y hx hy (fun he =>
          hn ((h.pair_iff hp hq hpx hqy).mpr ⟨rfl,((hr.at_iff x y).mp he).2.2⟩))
        obtain ⟨u,hu⟩ := pairCode_exists i z
        have huQ := h.pair_mem hi' hd hz hu
        refine ⟨u,huQ,(h.pair_iff huQ hp hu hpx).mpr
          ⟨rfl,((hr.at_iff z x).mp hzx).2.2⟩,fun r hrQ hru hrq => ?_⟩
        obtain ⟨a,ha,haz⟩ := ((h.2.2.2 r u).mp hru).2.2.below hu
        have haD := h.payload hrQ ha hd
        exact hsep a haD ((hr.at_iff a z).mpr ⟨haD,hz,haz⟩)
          ((hr.at_iff a y).mpr ⟨haD,hy,((h.pair_iff hrQ hq ha hqy).mp hrq).2⟩)
      · exact ⟨p,hp,h.order.1 p hp,incompatible hpx hqy he⟩
    · obtain ⟨i,hi',hij⟩ := hi j hj
      obtain ⟨A,_,t,ha,_,ho,_⟩ := hc i hi'
      obtain ⟨u,hu⟩ := pairCode_exists i t
      have huQ := h.pair_mem hi' ha ho.2.2.2.1 hu
      exact ⟨u,huQ,h.order.2.2.2.2 u huQ,incompatible hu hqy hij⟩
  · exact (hn (h.order.2.2.2.2 p hp)).elim

end Michael.Internal
