module

public import Michael.Forcing.GroundIndexSize

/-!
# Internal well-orders refining ordinal-valued ranks

One well-order of D breaks ties between elements of equal rank.
In particular the order by maximum of the coordinates of a pair has
all predecessors bounded by the square of a successor ordinal.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {X D F L R x y z : M}

private def rankBefore (F L p q : M) : Prop :=
  ∃ x y, graphAt F p x ∧ graphAt F q y ∧ (belongs x y ∨ (x = y ∧ graphAt L p q))

private def rankBeforeF : Code 4 :=
  exQ (exQ (graphAtF 0 2 4 ⊓ (graphAtF 0 3 5 ⊓
    (belongsF 4 5 ⊔ (sameF 4 5 ⊓ graphAtF 1 2 3)))))

omit [M ⊨ ZFC.theory] in
private theorem realize_rankBefore (F L p q : M) :
    rankBeforeF.Realize default (Fin.snoc (Fin.snoc ![F,L] p) q) ↔ rankBefore F L p q := by
  simp only [rankBeforeF,rankBefore,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_graphAt,realize_belongs,realize_same]
  rfl

theorem ground_rank_order (hX : ordinalSet X) (hf : functionGraph F D X) :
    ∃ R, groundWellOrder D R ∧ ∀ p q x y, graphAt R p q →
      graphAt F p x → graphAt F q y → belongs x y ∨ x = y := by
  obtain ⟨L,hl⟩ := ground_wellOrder D
  obtain ⟨R,hR⟩ := ground_graph D D rankBeforeF ![F,L]
  simp only [realize_rankBefore] at hR
  have dom {p x : M} (e : graphAt F p x) : belongs p D :=
    (show functionOn F D from ⟨X,hf⟩).domain e
  have hr (p q : M) : graphAt R p q ↔ rankBefore F L p q := by
    constructor
    · rintro ⟨t,ht,ht'⟩
      obtain ⟨_,_,_,_,he,hpq⟩ := (hR _).mp ht
      obtain ⟨rfl,rfl⟩ := ht'.inj hpq
      exact he
    · rintro ⟨x,y,hpx,hqy,e⟩
      obtain ⟨t,ht⟩ := pairCode_exists p q
      exact ⟨t,(hR t).mpr ⟨p,dom hpx,q,dom hqy,⟨x,y,hpx,hqy,e⟩,ht⟩,ht⟩
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_⟩
  · intro p q hpq
    obtain ⟨_,_,hp,hq,_⟩ := (hr _ _).mp hpq
    exact ⟨dom hp,dom hq⟩
  · intro p hp
    obtain ⟨x,y,hpx,hpy,h⟩ := (hr _ _).mp hp
    obtain rfl := hf.single (dom hpx) hpx hpy
    exact h.elim (ground_not_self x) (fun he => hl.2.1 p he.2)
  · intro p q r hpq hqr
    obtain ⟨x,y,hpx,hqy,e⟩ := (hr _ _).mp hpq
    obtain ⟨y',z,hqy',hrz,e'⟩ := (hr _ _).mp hqr
    obtain rfl := hf.single (dom hqy) hqy hqy'
    refine (hr _ _).mpr ⟨x,z,hpx,hrz,?_⟩
    rcases e with e | ⟨rfl,e⟩ <;> rcases e' with e' | ⟨rfl,e'⟩
    · exact .inl (hX.2 z (hf.value (dom hrz) hrz) _ e' _ e)
    · exact .inl e
    · exact .inl e'
    · exact .inr ⟨rfl,hl.2.2.1 _ _ _ e e'⟩
  · intro S hs hne
    obtain ⟨V,hV⟩ := ground_separate X (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![S,F]
    have hv (x : M) : belongs x V ↔ belongs x X ∧ ∃ p, belongs p S ∧ graphAt F p x := by
      simp only [hV,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_belongs,realize_graphAt]
      rfl
    obtain ⟨u,hu⟩ := hne
    obtain ⟨z,hz,huz,_⟩ := hf.2 _ (hs u hu)
    obtain ⟨x,hx,hm⟩ := ground_minimal
      (show ∃ x, belongs x V from ⟨z,(hv _).mpr ⟨hz,u,hu,huz⟩⟩)
    obtain ⟨hx,a,ha,hax⟩ := (hv _).mp hx
    obtain ⟨T,hT⟩ := ground_separate S (graphAtF 0 2 1) ![F,x]
    have ht (p : M) : belongs p T ↔ belongs p S ∧ graphAt F p x := by
      simp only [hT,realize_graphAt]
      rfl
    obtain ⟨p,hp,hmin⟩ := hl.2.2.2 T (fun p hp => hs p ((ht p).mp hp).1)
      ⟨a,(ht _).mpr ⟨ha,hax⟩⟩
    obtain ⟨hp,hpx⟩ := (ht _).mp hp
    refine ⟨p,hp,fun q hq hne => ?_⟩
    obtain ⟨y,hy,hqy,_⟩ := hf.2 _ (hs q hq)
    refine (hr _ _).mpr ⟨x,y,hpx,hqy,?_⟩
    rcases ground_ordinal_compare (hX.member hx) (hX.member hy) with h | rfl | h
    · exact .inl h
    · exact .inr ⟨rfl,hmin q ((ht _).mpr ⟨hq,hqy⟩) hne⟩
    · exact (hm y h ((hv y).mpr ⟨hy,q,hq,hqy⟩)).elim
  · intro p q x y h hp hq
    obtain ⟨_,_,hx,hy,e⟩ := (hr _ _).mp h
    obtain rfl := hf.single (dom hp) hp hx
    obtain rfl := hf.single (dom hq) hq hy
    exact e.imp_right And.left

/-- One coordinate of a pair dominates the other. -/
def groundPairRank (p x : M) : Prop :=
  ∃ a b, pairCode p a b ∧
    ((x = a ∧ (belongs b a ∨ b = a)) ∨ (x = b ∧ belongs a b))

def groundPairRankF : Code 2 :=
  exQ (exQ (pairCodeF 0 2 3 ⊓
    ((sameF 1 2 ⊓ (belongsF 3 2 ⊔ sameF 3 2)) ⊔ (sameF 1 3 ⊓ belongsF 2 3))))

omit [M ⊨ ZFC.theory] in
theorem realize_groundPairRank (p x : M) :
    groundPairRankF.Realize default
      (Fin.snoc (Fin.snoc (default : Fin 0 → M) p) x) ↔ groundPairRank p x := by
  simp only [groundPairRankF,groundPairRank,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_pairCode,
    realize_belongs,realize_same]
  rfl

theorem ground_pair_rank (hX : ordinalSet X) (hd : groundProduct D X X) :
    ∃ F, functionGraph F D X ∧ ∀ p x, graphAt F p x → groundPairRank p x := by
  have unique (p : M) (hp : belongs p D) : ∃! x, groundPairRank p x := by
    obtain ⟨a,ha,b,hb,hp⟩ := (hd _).mp hp
    have h : ∃ x, groundPairRank p x := by
      rcases ground_ordinal_compare (hX.member hb) (hX.member ha) with h | h | h
      · exact ⟨a,a,b,hp,.inl ⟨rfl,.inl h⟩⟩
      · exact ⟨a,a,b,hp,.inl ⟨rfl,.inr h⟩⟩
      · exact ⟨b,a,b,hp,.inr ⟨rfl,h⟩⟩
    obtain ⟨x,he⟩ := h
    refine ⟨x,he,?_⟩
    rintro y ⟨a',b',hp',hy⟩
    obtain ⟨u,v,hp'',hx⟩ := he
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    obtain ⟨rfl,rfl⟩ := hp.inj hp''
    have dis (h : belongs b a ∨ b = a) (h' : belongs a b) : False := by
      rcases h with h | rfl
      · exact ground_not_self a ((hX.member ha).1 _ h _ h')
      · exact ground_not_self _ h'
    rcases hy with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases hx with ⟨rfl,h'⟩ | ⟨rfl,h'⟩
    · rfl
    · exact (dis h h').elim
    · exact (dis h' h).elim
    · rfl
  obtain ⟨B,F,hF,he⟩ := ground_function D groundPairRankF (default : Fin 0 → M)
    (by simp only [realize_groundPairRank]; exact unique)
  simp only [realize_groundPairRank] at he
  have hr (p x : M) (e : graphAt F p x) : groundPairRank p x :=
    (he p ((show functionOn F D from ⟨B,hF.1⟩).domain e) x).mp e
  refine ⟨F,hF.1.widen ?_,hr⟩
  intro x hx
  obtain ⟨p,hp,hpx⟩ := hF.2 x hx
  obtain ⟨a,ha,b,hb,hp⟩ := (hd _).mp hp
  obtain ⟨u,v,hu,h⟩ := hr p x hpx
  obtain ⟨rfl,rfl⟩ := hp.inj hu
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ha
  · exact hb

theorem groundProduct.rank_order (hd : groundProduct D X X) (hx : ordinalSet X) :
    ∃ R, groundWellOrder D R ∧ ∀ p, belongs p D → ∃ x, belongs x X ∧
      ∀ q, graphAt R q p → ∃ a b, pairCode q a b ∧
        (belongs a x ∨ a = x) ∧ (belongs b x ∨ b = x) := by
  obtain ⟨F,hf,hr⟩ := ground_pair_rank hx hd
  obtain ⟨R,ho,hs⟩ := ground_rank_order hx hf
  refine ⟨R,ho,fun p hp => ?_⟩
  obtain ⟨x,hx',hpx,_⟩ := hf.2 _ hp
  refine ⟨x,hx',fun q hq => ?_⟩
  obtain ⟨y,_,hqy,_⟩ := hf.2 _ (ho.1 _ _ hq).1
  have e := hs _ _ _ _ hq hqy hpx
  have lower (a : M) (ha : belongs a y ∨ a = y) : belongs a x ∨ a = x := by
    rcases ha with ha | rfl
    · rcases e with e | rfl
      · exact .inl (hx.2 x hx' _ e _ ha)
      · exact .inl ha
    · exact e
  obtain ⟨a,b,hpair,h⟩ := hr q y hqy
  refine ⟨a,b,hpair,?_⟩
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ⟨e,lower _ h⟩
  · exact ⟨lower _ (.inl h),e⟩

end Michael.Internal
