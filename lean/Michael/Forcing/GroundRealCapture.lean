module

public import Michael.Forcing.GroundTrace

/-!
# Real capture with nonstandard natural numbers

The generic embedding preserves the ground omega and products. A trace
on a product therefore transports graphs of functions, in particular
reals, to a proper prefix under the internal chain bound.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t K D A w B κ I C T F Q S b X Y : M}

namespace GroundGeneric

variable {G H : Set M} (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
variable (hq : GroundGeneric Q S H) (hs : forcingOrder Q S b)

/-- The image of omega is minimal even among new inductive sets. -/
theorem embed_omega (hw : omegaSet w) : omegaSet (hg.embed ho w) := by
  let _ := hg.zfc ho
  refine ⟨hg.embed_inductive ho hw.1,?_⟩
  intro A hA u hu
  by_contra hn
  obtain ⟨D,hD⟩ := ground_separate (hg.embed ho w) (notQ (belongsF 1 0)) ![A]
  have hd (v : hg.Extension ho.preorder) : belongs v D ↔
      belongs v (hg.embed ho w) ∧ ¬ belongs v A := by
    simp only [hD,notQ,BoundedFormula.realize_not,realize_belongs]
    rfl
  obtain ⟨v,hv,hmin⟩ := ground_minimal (show ∃ v, belongs v D from ⟨u,(hd u).mpr ⟨hu,hn⟩⟩)
  obtain ⟨hv',hn'⟩ := (hd v).mp hv
  obtain ⟨n,hnw,rfl⟩ := (hg.belongs_embed_iff ho v w).mp hv'
  apply hn'
  rcases hw.zero_or_successor hnw with he | ⟨m,hm,hms⟩
  · obtain ⟨e,heA,he'⟩ := hA.1
    exact (he'.unique (hg.embed_empty ho he)) ▸ heA
  · have hmA : belongs (hg.embed ho m) A := by
      by_contra h
      exact hmin _ ((hg.embed_mem ho m n).mpr ((hms m).mpr (.inr rfl)))
        ((hd _).mpr ⟨(hg.embed_mem ho m w).mpr hm,h⟩)
    obtain ⟨s,hsA,hs'⟩ := hA.2 _ hmA
    exact (hs'.unique (hg.embed_successor ho hms)) ▸ hsA

theorem embed_product (hd : groundProduct D X Y) :
    groundProduct (hg.embed ho D) (hg.embed ho X) (hg.embed ho Y) := by
  let _ := hg.zfc ho
  intro u
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := (hg.belongs_embed_iff ho u D).mp hu
    obtain ⟨x,hx,y,hy,hp'⟩ := (hd p).mp hp
    exact ⟨_,(hg.embed_mem ho x X).mpr hx,_,(hg.embed_mem ho y Y).mpr hy,
      (hg.embed_pair ho p x y).mpr hp'⟩
  · rintro ⟨x,hx,y,hy,hp⟩
    obtain ⟨a,ha,rfl⟩ := (hg.belongs_embed_iff ho x X).mp hx
    obtain ⟨b,hb,rfl⟩ := (hg.belongs_embed_iff ho y Y).mp hy
    obtain ⟨p,hp'⟩ := pairCode_exists a b
    exact (hg.belongs_embed_iff ho u D).mpr
      ⟨p,(hd p).mpr ⟨a,ha,b,hb,hp'⟩,hp.unique ((hg.embed_pair ho p a b).mpr hp')⟩

/-- Graph transfer compares two extensions only on the indicated
checked sets. The extensions need not be identified as types. -/
theorem function_of_trace (hd : groundProduct D X Y)
    {f : hg.Extension ho.preorder} {g : hq.Extension hs.preorder}
    (hsub : isSubset g (hq.embed hs D))
    (he : ∀ p, belongs p D → (belongs (hg.embed ho p) f ↔ belongs (hq.embed hs p) g))
    (hf : functionGraph f (hg.embed ho X) (hg.embed ho Y)) :
    functionGraph g (hq.embed hs X) (hq.embed hs Y) ∧
    ∀ x, belongs x X → ∀ y, belongs y Y →
      (graphAt f (hg.embed ho x) (hg.embed ho y) ↔ graphAt g (hq.embed hs x) (hq.embed hs y)) := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  have hg' (p) (hp : belongs p g) := ((hq.embed_product hs hd) p).mp (hsub p hp)
  have eq (x) (hx : belongs x X) (y) (hy : belongs y Y) :
      graphAt f (hg.embed ho x) (hg.embed ho y) ↔ graphAt g (hq.embed hs x) (hq.embed hs y) := by
    obtain ⟨p,hp⟩ := pairCode_exists x y
    rw [graphAt_iff ((hg.embed_pair ho p x y).mpr hp),graphAt_iff ((hq.embed_pair hs p x y).mpr hp)]
    exact he p ((hd p).mpr ⟨x,hx,y,hy,hp⟩)
  refine ⟨⟨hg',?_⟩,eq⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (hq.belongs_embed_iff hs u X).mp hu
  obtain ⟨v,hv,hxv,huniq⟩ := hf.2 _ ((hg.embed_mem ho x X).mpr hx)
  obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho v Y).mp hv
  refine ⟨_,(hq.embed_mem hs y Y).mpr hy,(eq x hx y hy).mp hxv,?_⟩
  rintro z hz
  obtain ⟨p,hp,hpair⟩ := hz
  obtain ⟨_,_,_,hz',hp'⟩ := hg' p hp
  obtain ⟨_,rfl⟩ := hpair.inj hp'
  obtain ⟨a,ha,rfl⟩ := (hq.belongs_embed_iff hs z Y).mp hz'
  exact congrArg (hq.embed hs) (hg.embed_injective ho
    (huniq _ ((eq x hx a ha).mpr ⟨p,hp,hpair⟩)))

end GroundGeneric

theorem groundIndexSystem.function_capture (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (hx : embeds X K) (hy : embeds Y K) (f : GroundName P) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, (hf : groundPrefixStage P R T C w j Q S b F) →
      ∃ z : GroundName Q, ∀ {G : Set M} (hg : GroundGeneric P R G),
        let hq := hg.project ho.preorder hf.proj
        functionGraph (hg.interpret ho.preorder f) (hg.embed ho X) (hg.embed ho Y) →
        functionGraph (hq.interpret hf.order.preorder z) (hq.embed hf.order X) (hq.embed hf.order Y) ∧
        ∀ x, belongs x X → ∀ y, belongs y Y →
          (graphAt (hg.interpret ho.preorder f) (hg.embed ho x) (hg.embed ho y) ↔
            graphAt (hq.interpret hf.order.preorder z) (hq.embed hf.order x) (hq.embed hf.order y)) := by
  obtain ⟨D,hd,_⟩ := ground_product X Y
  obtain ⟨W,hw,hw'⟩ := h.size.2
  obtain ⟨i,hi,he⟩ := h.trace ht hh hr ho hc ((hd.embeds hw hx hy).trans hw') f
  refine ⟨i,hi,fun j hj hs Q S b F hf => ?_⟩
  obtain ⟨z,hz⟩ := he j hj hs Q S b F hf
  exact ⟨z,fun {G} hg => hg.function_of_trace ho (hg.project ho.preorder hf.proj)
    hf.order hd (hz hg).1 (hz hg).2⟩

/-- Every real in the final extension occurs in a proper prefix and all
later prefixes. The equality of the reals is expressed on all members
of the internal omega. -/
theorem groundIndexSystem.real_capture (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) {G : Set M} (hg : GroundGeneric P R G)
    {f : hg.Extension ho.preorder} (hf : functionGraph f (hg.embed ho w) (hg.embed ho w)) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, (hs : groundPrefixStage P R T C w j Q S b F) →
        let hq := hg.project ho.preorder hs.proj
        ∃ z : hq.Extension hs.order.preorder,
          functionGraph z (hq.embed hs.order w) (hq.embed hs.order w) ∧
          ∀ x, belongs x w → ∀ y, belongs y w →
            (graphAt f (hg.embed ho x) (hg.embed ho y) ↔
              graphAt z (hq.embed hs.order x) (hq.embed hs.order y)) := by
  have hw : embeds w K := embeds.subset (h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal))
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨i,hi,he⟩ := h.function_capture ht hh hr ho hc hw hw a
  refine ⟨i,hi,fun j hj hj' Q S b F hs => ?_⟩
  obtain ⟨z,hz⟩ := he j hj hj' Q S b F hs
  exact ⟨_,hz hg hf⟩

end Michael.Internal
