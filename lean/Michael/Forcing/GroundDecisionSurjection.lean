module

public import Michael.Forcing.GroundDecisionBounds
public import Michael.Forcing.GroundRegularOrder
public import Michael.Forcing.GroundForcedTheory

/-!
# A collapsing surjection supplies an internal decision table

The passage to a generic quotient is used only to prove an implication
between fixed first-order assertions. The graph of possible decisions
is formed by Separation in the base. This file proves the implication
for countable bases. The final preservation statement is transferred
to arbitrary bases in GroundPreservation.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p A B W K w x y q : M} {G : Set M}

theorem groundDecisionTable.not_onto (h : groundDecisionTable R p A B W)
    (ho : preorderOn P R) (hp : belongs p P) (hw : omegaSet w) (hK : groundHartogs w K)
    (hc : groundChainBound P R K) (hcap : groundCountableCapture P R w K)
    (hb : cardinalSet B) (ha : belongs A B) : ¬groundDecisionOnto R p A B W := by
  intro hu
  have ha' := hb.1.member ha
  have hwK : isSubset w K := hK.cardinal.1.1 _ (hK.above hw.ordinal)
  rcases ground_ordinal_compare hb.1 hK.cardinal.1 with hBK | rfl | hKB
  · have hn : ¬belongs w B := fun e => hb.no_embed e (hK.small _ hBK)
    have hAw : belongs A w := by
      rcases ground_ordinal_compare hb.1 hw.ordinal with h | rfl | h
      · exact hw.transitive _ h _ ha
      · exact ha
      · exact (hn h).elim
    obtain ⟨f,hf⟩ := h.finite_surjection ho hp hw hAw hu
    exact hb.2 _ ha f hf
  · obtain ⟨q,D,hq,hd,he⟩ := hcap p hp A ha W h
    apply hK.large
    apply hd.of_subset
    intro y hy
    obtain ⟨x,r,hx,hr,_,hy',e⟩ := hu y hy q hq
    exact he x hx r y ⟨hr,hy',e⟩
  · have size := hK.cardinal.1.indexSize hw hwK
    rcases ground_ordinal_compare ha' hK.cardinal.1 with e | rfl | e
    · exact hb.no_embed hKB (h.union_bound ho hp hc size (embeds.subset (hK.cardinal.1.1 _ e)) hu)
    · exact hb.no_embed ha (h.union_bound ho hp hc size (embeds.refl _) hu)
    · have sub : isSubset K A := ha'.1 _ e
      have hca : groundChainBound P R A := fun D hD => (hc D hD).weaken sub
      have hwa : isSubset w A := fun j hj => sub j (hwK j hj)
      exact hb.no_embed ha (h.union_bound ho hp hca (ha'.indexSize hw hwa) (embeds.refl _) hu)

def forcingOrder.forcesSurjection (ho : forcingOrder P R t) (p : M) (f : GroundName P)
    (A B : M) : Prop :=
  groundForces P R (surjectiveGraphF (0 : Fin 3) 1 2) p
    ![f.val,(ho.check A).val,(ho.check B).val]

def forcingOrder.decidesValue (ho : forcingOrder P R t) (p : M) (f : GroundName P)
    (x y : M) : Prop :=
  groundForcedGraph P R p f.val (ho.check x).val (ho.check y).val

theorem GroundGeneric.surjection_iff (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (f : GroundName P) (A B : M) :
    surjectiveGraph (hg.interpret ho.preorder f) (hg.embed ho A) (hg.embed ho B) ↔
      ∃ p ∈ G, ho.forcesSurjection p f A B := by
  let v : Fin 3 → GroundName P := ![f,ho.check A,ho.check B]
  have he : Subtype.val ∘ v = ![f.val,(ho.check A).val,(ho.check B).val] := by
    funext j
    fin_cases j <;> rfl
  have h := hg.truth ho.preorder (surjectiveGraphF (0 : Fin 3) 1 2) v
  rw [realize_surjectiveGraph,he] at h
  exact h

theorem GroundGeneric.value_iff (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (f : GroundName P) (x y : M) :
    graphAt (hg.interpret ho.preorder f) (hg.embed ho x) (hg.embed ho y) ↔
      ∃ p ∈ G, ho.decidesValue p f x y := by
  let v : Fin 3 → GroundName P := ![f,ho.check x,ho.check y]
  have he : Subtype.val ∘ v = ![f.val,(ho.check x).val,(ho.check y).val] := by
    funext j
    fin_cases j <;> rfl
  have h := hg.truth ho.preorder (graphAtF (0 : Fin 3) 1 2) v
  rw [realize_graphAt,he] at h
  exact h

theorem forcingOrder.decision_values (ho : forcingOrder P R t) (f : GroundName P) (B : M) :
    ∃ W, ∀ p, belongs p P → ∀ x, belongs x B → ∀ y, belongs y B →
      (atomLookup W p x y ↔ ho.decidesValue p f x y) := by
  obtain ⟨W,h⟩ := ground_table P B
    (exQ (exQ (checkedNameF 0 2 5 7 ⊓
      (checkedNameF 0 2 6 8 ⊓ groundForcedGraphF 0 1 4 3 7 8)))) ![P,R,t,f.val]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_checkedName,realize_groundForcedGraph] at h
  refine ⟨W,fun p hp x hx y hy => (h p hp x hx y hy).trans ?_⟩
  change (∃ a b, checkedName P t x a ∧ checkedName P t y b ∧ groundForcedGraph P R p f.val a b) ↔ _
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    rw [ha.unique (ho.checked x),hb.unique (ho.checked y)] at e
    exact e
  · exact fun h => ⟨_,_,ho.checked x,ho.checked y,h⟩

variable [Countable M]

/-- A name for a surjection between checked ordinals yields a table
of dense consistent decisions with every requested output dense. -/
theorem forcingOrder.forcesSurjection.table {ho : forcingOrder P R t}
    {f : GroundName P} (h : ho.forcesSurjection p f A B) (hs : isSubset A B) :
    ∃ W, groundDecisionTable R p A B W ∧ groundDecisionOnto R p A B W := by
  obtain ⟨W,hw⟩ := ho.decision_values f B
  have realize {G : Set M} (hg : GroundGeneric P R G) (hp : p ∈ G) :=
    (hg.surjection_iff ho f A B).mpr ⟨p,hp,h⟩
  have get {q x y : M} {G : Set M} (hg : GroundGeneric P R G) (hq : q ∈ G) (hqp : graphAt R q p)
      (hx : belongs x A) (hy : belongs y B)
      (he : graphAt (hg.interpret ho.preorder f) (hg.embed ho x) (hg.embed ho y)) :
      ∃ r, graphAt R r q ∧ groundDecision R p B W x r y := by
    obtain ⟨r,hr,hf⟩ := (hg.value_iff ho f x y).mp he
    obtain ⟨s,hs',hsq,hsr⟩ := hg.directed hq hr
    have hval : ho.decidesValue s f x y :=
      groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
        (v := ![f.val,(ho.check x).val,(ho.check y).val]) hf ho.preorder hsr
    exact ⟨s,hsq,ho.2.2.1 _ _ _ hsq hqp,hy,
      (hw _ (hg.domain hs') _ (hs _ hx) _ hy).mpr hval⟩
  refine ⟨W,fun x hx => ⟨?_,?_⟩,?_⟩
  · rintro q y r z ⟨hqp,hy,he⟩ ⟨hrp,hz,he'⟩ ⟨s,hsq,hsr⟩
    obtain ⟨G,hsG,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hsq).1
    have hq := hg.upward hsG hsq
    have hr := hg.upward hsG hsr
    have hf := realize hg (hg.upward hq hqp)
    have h₁ := (hg.value_iff ho f x y).mpr
      ⟨q,hq,(hw q (hg.domain hq) x (hs _ hx) y hy).mp he⟩
    have h₂ := (hg.value_iff ho f x z).mpr
      ⟨r,hr,(hw r (hg.domain hr) x (hs _ hx) z hz).mp he'⟩
    exact hg.embed_injective ho (hf.1.single ((hg.embed_mem ho _ _).mpr hx) h₁ h₂)
  · intro q hqp
    obtain ⟨G,hq,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hqp).1
    have hf := realize hg (hg.upward hq hqp)
    obtain ⟨b,hb,hxb,_⟩ := hf.1.2 _ ((hg.embed_mem ho _ _).mpr hx)
    obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho b B).mp hb
    obtain ⟨r,hr,e⟩ := get hg hq hqp hx hy hxb
    exact ⟨r,y,hr,e⟩
  · intro y hy q hqp
    obtain ⟨G,hq,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hqp).1
    have hf := realize hg (hg.upward hq hqp)
    obtain ⟨a,ha,hay⟩ := hf.2 _ ((hg.embed_mem ho _ _).mpr hy)
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho a A).mp ha
    obtain ⟨r,hr,e⟩ := get hg hq hqp hx hy hay
    exact ⟨x,r,hx,hr,e⟩

theorem GroundGeneric.preserves_of_capture (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hK : groundHartogs w K)
    (hc : groundChainBound P R K) (hcap : groundCountableCapture P R w K)
    (hb : cardinalSet B) : cardinalSet (hg.embed ho B) := by
  refine ⟨(hg.embed_ordinal ho B).mpr hb.1,?_⟩
  intro a ha f hf
  obtain ⟨A,hA,rfl⟩ := (hg.belongs_embed_iff ho a B).mp ha
  obtain ⟨u,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨p,hp,h⟩ := (hg.surjection_iff ho u A B).mp hf
  obtain ⟨W,hW,hu⟩ := h.table (hb.1.1 A hA)
  exact hW.not_onto ho.preorder (hg.domain hp) hw hK hc hcap hb hA hu

end Michael.Internal
