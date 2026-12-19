module

public import Michael.Forcing.GroundStageFamilies
public import Michael.Forcing.GroundHistoryUnion

/-! # Projections between two prefixes of the same iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R T C w K κ δ β Q S b F Q' S' b' F' J V W X : M}

theorem groundPrefixStage.between
    (hδ : groundPrefixStage P R T C w δ Q S b F)
    (hβ : groundPrefixStage P R T C w β Q' S' b' F')
    (hw : omegaSet w) (hC : groundAlphabet κ K C) (ht : groundRules T κ C w)
    (hδκ : isSubset δ κ) (hβδ : isSubset β δ) (hβt : transitiveSet β) :
    ∃ J, groundPrefixStage Q S T C w β Q' S' b' J := by
  obtain ⟨J,hJ,_⟩ := ground_history_projection hδ.histories hβ.histories hβδ
  have hj := hJ.projection hw hC ht hδκ hβδ hβt
    hδ.histories hβ.histories hδ.relation hβ.relation
  refine ⟨J,hβ.histories,hβ.relation,hβ.blank,hβ.order,hJ,hj,hJ.1,?_⟩
  intro a ha
  obtain ⟨p,⟨hp,ha',_,_⟩,_⟩ := ((hβ.histories a).mp ha).extend hw hC hδκ hβδ
  have hpQ := (hδ.histories p).mpr hp
  exact ⟨p,hpQ,(hJ.at_iff hδ.histories hpQ a).mpr ha'⟩

theorem groundBitTransport.at_shorter_stage (h : groundBitTransport F V W)
    (hδ : groundPrefixStage P R T C w δ Q S b F)
    (hj : groundHistoryProjection J Q Q' β) (hh : groundHistories P κ C w)
    (hβδ : isSubset β δ) (hv : groundBits P R X V) (hw : groundBits Q S X W)
    (hd : ∀ i A, graphAt W i A → groundDepends J A) : groundAtBits P β V := by
  intro i A hi p q a hp hq hpa hqa hpA
  obtain ⟨B,hB,_⟩ := hw.1.entry (hv.1.domain hi)
  obtain ⟨r,hr,hpr,_⟩ := hδ.proj.graph.2 p hp
  obtain ⟨s,hs,hqs,_⟩ := hδ.proj.graph.2 q hq
  have hra : graphAt J r a := (hj.at_iff hδ.histories hr a).mpr
    (hpa.nested (hδ.restrict.2 p r hpr) ((hh p).mp hp).1.1 hβδ)
  have hsa : graphAt J s a := (hj.at_iff hδ.histories hs a).mpr
    (hqa.nested (hδ.restrict.2 q s hqs) ((hh q).mp hq).1.1 hβδ)
  exact (h i A B hi hB q s hqs).mpr
    (hd i B hB r s a hra hsa ((h i A B hi hB p r hpr).mp hpA))

theorem groundPrefixStage.below_supported_within
    (hf : groundPrefixStage P R T C w β Q S b F)
    (ht : groundRules T κ C w) (hh : groundHistories P δ C w)
    (hr : groundHistoryOrder R P T δ) (hδκ : isSubset δ κ) (hβt : transitiveSet β)
    {p q a c : M} (hp : graphAt F p a) (hq : graphAt F q c)
    (hs : ∀ k, groundActive q k → belongs k β)
    (he : graphAt S a c) : graphAt R p q := by
  have ff : functionOn F P := ⟨Q,hf.proj.graph⟩
  have hpP := ff.domain hp
  have hqP := ff.domain hq
  apply (hr.at_iff _ _).mpr
  refine ⟨hpP,hqP,ht.pad_above hδκ hβt ((hh p).mp hpP) ((hh q).mp hqP)
    (hf.restrict.2 _ _ hp) (hf.restrict.2 _ _ hq) ?_ ((hf.relation.at_iff a c).mp he).2.2⟩
  intro k x hk hx
  by_contra hn
  exact hk (hs k ⟨x,hx,hn⟩)

theorem groundPrefixStage.depends_within
    (hf : groundPrefixStage P R T C w β Q S b F)
    (ht : groundRules T κ C w) (hh : groundHistories P δ C w)
    (hr : groundHistoryOrder R P T δ) (ho : preorderOn P R)
    (hδκ : isSubset δ κ) (hβt : transitiveSet β)
    {D U : M} (hd : groundRegular P R D) (hu : groundPredense R D U)
    (hs : ∀ p, belongs p U → ∀ k, groundActive p k → belongs k β) : groundDepends F D := by
  intro p q a hp hq hpd
  apply (hd.2 q).mpr
  have hqP := (show functionOn F P from ⟨Q,hf.proj.graph⟩).domain hq
  refine ⟨hqP,fun r hrq => ?_⟩
  obtain ⟨c,_,hc,_⟩ := hf.proj.graph.2 _ (ho.2.1 _ _ hrq).1
  obtain ⟨r',hrp,hc'⟩ := hf.proj.lift hp (hf.proj.mono hc hq hrq)
  obtain ⟨u,hu',z,hzr,hzu⟩ := hu.2 _ (hd.1.2 _ _ hrp hpd)
  obtain ⟨v,_,hv,_⟩ := hf.proj.graph.2 _ (ho.2.1 _ _ hzr).1
  obtain ⟨a',_,ha',_⟩ := hf.proj.graph.2 _ (ho.2.1 _ _ hzu).2
  obtain ⟨s,hsr,hsv⟩ := hf.proj.lift hc (hf.proj.mono hv hc' hzr)
  have hsu := hf.below_supported_within ht hh hr hδκ hβt hsv ha'
    (hs u hu') (hf.proj.mono hv ha' hzu)
  exact ⟨s,hsr,hd.1.2 _ _ hsu (hu.1 u hu')⟩

end Michael.Internal
