module

public import Michael.Forcing.GroundPredense
public import Michael.Forcing.GroundProjection
public import Michael.Forcing.GroundSmallCodes

/-!
# Localization of small families of internal Boolean values

A regular lower set with a predense subset supported on a prefix is
constant on the fibres of the history projection. Its direct image
is a regular set on the prefix order. Under the internal chain bound
one prefix works for the whole small family and every later stage.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R K D U A w B κ I C T F Q S b i j E : M}

/-- Membership is determined by the image under F. -/
def groundDepends (F D : M) : Prop :=
  ∀ p q a, graphAt F p a → graphAt F q a → belongs p D → belongs q D

def groundDependsF (F D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc
  let q := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  allQ (allQ (allQ (impQ (graphAtF (l F) p a) (impQ (graphAtF (l F) q a)
    (impQ (belongsF p (l D)) (belongsF q (l D)))))))

theorem realize_groundDepends (F D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDependsF F D).Realize a v ↔ groundDepends (v F) (v D) := by
  simp only [groundDependsF,groundDepends,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

/-- The complete projection to a proper initial segment. -/
structure groundPrefixStage (P R T C w i Q S b F : M) : Prop where
  histories : groundHistories Q i C w
  relation : groundHistoryOrder S Q T i
  blank : groundBlank b i
  order : forcingOrder Q S b
  restrict : groundHistoryProjection F P Q i
  proj : GroundProjection F P R Q S
  onto : surjectiveGraph F P Q

variable [M ⊨ ZFC.theory]

theorem groundIndexSystem.prefixStage (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hi : belongs i κ) :
    ∃ Q S b F, groundPrefixStage P R T C w i Q S b F := by
  have sub : isSubset i κ := h.second.cardinal.1.1 _ hi
  have tr : transitiveSet i := h.second.cardinal.1.2 _ hi
  obtain ⟨Q,S,b,hq,hs,hb,ho⟩ := ht.order h.alphabet sub tr
  obtain ⟨F,hF,_⟩ := ground_history_projection hh hq sub
  have hid : isSubset κ κ := fun _ h => h
  have proj := hF.projection h.omega h.alphabet ht hid sub tr hh hq hr hs
  refine ⟨Q,S,b,F,hq,hs,hb,ho,hF,proj,hF.1,fun a ha => ?_⟩
  obtain ⟨p,⟨hp,ha',_,_⟩,_⟩ := ((hq _).mp ha).extend h.omega h.alphabet hid sub
  have hp' := (hh _).mpr hp
  exact ⟨p,hp',(hF.at_iff hh hp' _).mpr ha'⟩

theorem groundPrefixStage.below_supported (h : groundPrefixStage P R T C w i Q S b F)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hi : transitiveSet i)
    {p q a c : M} (hp : graphAt F p a) (hq : graphAt F q c)
    (hs : ∀ k, groundActive q k → belongs k i)
    (he : graphAt S a c) : graphAt R p q := by
  have hf : functionOn F P := ⟨Q,h.proj.graph⟩
  have hp' := hf.domain hp
  have hq' := hf.domain hq
  apply (hr.at_iff _ _).mpr
  refine ⟨hp',hq',ht.pad_above (fun _ h => h) hi ((hh p).mp hp') ((hh q).mp hq')
    (h.restrict.2 _ _ hp) (h.restrict.2 _ _ hq) ?_ ((h.relation.at_iff a c).mp he).2.2⟩
  intro k x hk hx
  by_contra hn
  exact hk (hs k ⟨x,hx,hn⟩)

theorem groundPrefixStage.depends (h : groundPrefixStage P R T C w i Q S b F)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R) (hi : transitiveSet i)
    (hd : groundRegular P R D) (hu : groundPredense R D U)
    (hs : ∀ p, belongs p U → ∀ k, groundActive p k → belongs k i) : groundDepends F D := by
  intro p q a hp hq hpd
  apply (hd.2 q).mpr
  have hq' := (show functionOn F P from ⟨Q,h.proj.graph⟩).domain hq
  refine ⟨hq',fun r hrq => ?_⟩
  obtain ⟨c,_,hc,_⟩ := h.proj.graph.2 _ (ho.2.1 _ _ hrq).1
  obtain ⟨r',hrp,hc'⟩ := h.proj.lift hp (h.proj.mono hc hq hrq)
  obtain ⟨u,hu',z,hzr,hzu⟩ := hu.2 _ (hd.1.2 _ _ hrp hpd)
  obtain ⟨v,_,hv,_⟩ := h.proj.graph.2 _ (ho.2.1 _ _ hzr).1
  obtain ⟨a',_,ha',_⟩ := h.proj.graph.2 _ (ho.2.1 _ _ hzu).2
  obtain ⟨s,hsr,hsv⟩ := h.proj.lift hc (h.proj.mono hv hc' hzr)
  have hsu := h.below_supported ht hh hr hi hsv ha' (hs u hu') (h.proj.mono hv ha' hzu)
  exact ⟨s,hsr,hd.1.2 _ _ hsu (hu.1 u hu')⟩

omit [M ⊨ ZFC.theory] in
theorem groundDepends.read (h : groundDepends F D) (he : groundGraphImage F D E)
    {p a : M} (hp : graphAt F p a) : belongs p D ↔ belongs a E := by
  refine ⟨fun hd => (he a).mpr ⟨p,hd,hp⟩,fun ha => ?_⟩
  obtain ⟨q,hqd,hq⟩ := (he a).mp ha
  exact h q p a hq hp hqd

theorem groundPrefixStage.regular_image (h : groundPrefixStage P R T C w i Q S b F)
    (ho : preorderOn P R) (hd : groundRegular P R D) (hf : groundDepends F D)
    (he : groundGraphImage F D E) : groundRegular Q S E := by
  have sub := he.subset h.proj.graph hd.1.1
  have lo : groundLower Q S E := by
    refine ⟨sub,fun a c hca ha => ?_⟩
    obtain ⟨p,hp,hpa⟩ := (he _).mp ha
    obtain ⟨q,hqp,hqc⟩ := h.proj.lift hpa hca
    exact (he _).mpr ⟨q,hd.1.2 _ _ hqp hp,hqc⟩
  refine ⟨lo,fun a => ⟨fun ha => ⟨sub _ ha,?_⟩,?_⟩⟩
  · intro c hca
    exact ⟨c,h.order.1 _ (h.order.2.1 _ _ hca).1,lo.2 _ _ hca ha⟩
  · rintro ⟨ha,ha'⟩
    obtain ⟨p,hp,hpa⟩ := h.onto.2 _ ha
    apply (hf.read he hpa).mp
    apply (hd.2 p).mpr
    refine ⟨hp,fun q hqp => ?_⟩
    obtain ⟨c,_,hqc,_⟩ := h.proj.graph.2 _ (ho.2.1 _ _ hqp).1
    obtain ⟨d,hdc,hde⟩ := ha' _ (h.proj.mono hqc hpa hqp)
    obtain ⟨z,hzq,hzd⟩ := h.proj.lift hqc hdc
    exact ⟨z,hzq,(hf.read he hzd).mpr hde⟩

/-- A common prefix for all values of a small family, with stability
under enlarging the prefix. The equivalence is pointwise on conditions. -/
theorem groundIndexSystem.localize (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hc : groundChainBound P R K) (ha : embeds A K)
    (hd : ∀ D, belongs D A → groundRegular P R D) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, groundPrefixStage P R T C w j Q S b F →
      ∀ D, belongs D A → groundDepends F D ∧
        ∃ E, groundGraphImage F D E ∧ groundRegular Q S E ∧
          ∀ p a, graphAt F p a → (belongs p D ↔ belongs a E) := by
  obtain ⟨i,hi,hi'⟩ := h.bound_predense hh ho hc ha (fun D hD => (hd D hD).1.1)
  refine ⟨i,hi,fun j hj hs Q S b F hf D hD => ?_⟩
  obtain ⟨U,hu,hU⟩ := hi' _ hD
  have dep := hf.depends ht hh hr ho (h.second.cardinal.1.2 _ hj) (hd _ hD) hu
    (fun p hp k hk => hs k (hU p hp k hk))
  obtain ⟨E,he,_⟩ := ground_graph_image hf.proj.graph (hd D hD).1.1
  exact ⟨dep,E,he,hf.regular_image ho (hd D hD) dep he,fun _ _ hp => dep.read he hp⟩

end Michael.Internal
