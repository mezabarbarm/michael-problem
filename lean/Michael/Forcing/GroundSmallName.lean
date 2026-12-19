module

public import Michael.Forcing.GroundRegularStage
public import Michael.Forcing.GroundForcedTheory
public import Michael.Forcing.GroundDecisionBounds
public import Michael.Forcing.GroundMaximum

/-!
# A small name for a forced small nonempty set

A surjection from the checked index set onto the forced carrier gives
one total name at each ground index. Internal uniformization and the
maximum principle give a graph of those names. The range of this graph
is exactly the child set of the new name, with all weights at the top.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R b p Q K Z m F J : M}

def groundForcedEmbeds (P R p Q k : M) : Prop :=
  groundForces P R (embedsF (0 : Fin 2) 1) p ![Q,k]

def groundForcedEmbedsF (P R p Q k : Fin n) : Code n :=
  groundForcesF (embedsF (0 : Fin 2) 1) P R p ![Q,k]

theorem realize_groundForcedEmbeds (P R p Q k : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundForcedEmbedsF P R p Q k).Realize a v ↔
      groundForcedEmbeds (v P) (v R) (v p) (v Q) (v k) := by
  rw [groundForcedEmbedsF,realize_groundForces,groundForcedEmbeds]
  have he : v ∘ ![Q,k] = ![v Q,v k] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

variable [M ⊨ ZFC.theory]

/-- A name listing exactly a prescribed set of children with top weights. -/
theorem ground_listing_name (hb : belongs b P) (hj : ∀ y, belongs y J → groundName P y) :
    ∃ Q, groundName P Q ∧ groundChildren J Q ∧
      ∀ y s, graphAt Q y s ↔ belongs y J ∧ s = b := by
  obtain ⟨U,hu,hju⟩ := ground_name_pool hj
  obtain ⟨Q,hQ,he⟩ := ground_relation_name hu (belongsF 2 0 ⊓ sameF 3 1) ![J,b]
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_same] at he
  have h (y s : M) : graphAt Q y s ↔ belongs y J ∧ s = b := by
    refine (he y s).trans ⟨fun e => e.2.2,?_⟩
    rintro ⟨hy,rfl⟩
    exact ⟨hju y hy,hb,hy,rfl⟩
  exact ⟨Q,hQ,fun y => ⟨fun hy => ⟨b,(h y b).mpr ⟨hy,rfl⟩⟩,
    fun ⟨s,hs⟩ => ((h y s).mp hs).1⟩,h⟩

/-- A whole family of maximum-principle witnesses indexed by a ground
set is chosen by one graph of the model. -/
theorem forcingOrder.value_names (ho : forcingOrder P R b) (f : GroundName P)
    (h : ∀ i, belongs i K → ∃ y, groundName P y ∧
      groundForcedGraph P R p f.val (ho.check i).val y) :
    ∃ F, functionOn F K ∧ ∀ i y, graphAt F i y → groundName P y ∧
      groundForcedGraph P R p f.val (ho.check i).val y := by
  let φ : Code 7 := groundNameF 0 6 ⊓
    exQ (checkedNameF 0 2 5 7 ⊓ groundForcedGraphF 0 1 3 4 7 6)
  have he (i y : M) : φ.Realize default (Fin.snoc (Fin.snoc ![P,R,b,p,f.val] i) y) ↔
      groundName P y ∧ groundForcedGraph P R p f.val (ho.check i).val y := by
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_groundName,realize_checkedName,realize_groundForcedGraph]
    refine and_congr_right fun _ => ?_
    change (∃ x, checkedName P b i x ∧ groundForcedGraph P R p f.val x y) ↔ _
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact hx.unique (ho.checked i) ▸ hxy
    · exact fun hxy => ⟨_,ho.checked i,hxy⟩
  obtain ⟨F,hF,hv⟩ := ground_uniformize K φ ![P,R,b,p,f.val] (fun i hi => by
    simp only [he]
    exact h i hi)
  exact ⟨F,hF,fun i y hy => (he i y).mp (hv i y hy)⟩

section Countable

variable [Countable M]

private theorem named_surjection (ho : forcingOrder P R b) (hp : belongs p P)
    (q m : GroundName P) (hm : groundForceMem P R p m.val q.val)
    (hk : groundForcedEmbeds P R p q.val (ho.check K).val) :
    ∃ f : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      surjectiveGraph (hg.interpret ho.preorder f) (hg.embed ho K)
        (hg.interpret ho.preorder q) := by
  let v : Fin 2 → GroundName P := ![q,ho.check K]
  let φ : Code 3 := surjectiveGraphF 2 1 0
  have he : Subtype.val ∘ v = ![q.val,(ho.check K).val] := by
    funext i
    fin_cases i <;> rfl
  have hex : groundForces P R φ.ex p (Subtype.val ∘ v) := by
    apply (groundForces_iff_generics ho.preorder hp φ.ex v).mpr
    intro G hg hpg
    let : hg.Extension ho.preorder ⊨ ZFC.theory := hg.zfc ho
    have h := (hg.truth ho.preorder (embedsF (0 : Fin 2) 1) v).mpr
      ⟨p,hpg,by rw [he]; exact hk⟩
    rw [realize_embeds] at h
    have hm' := (hg.interpret_mem ho.preorder m q).mpr ⟨p,hpg,hm⟩
    obtain ⟨g,hg'⟩ := h.surjection hm'
    exact BoundedFormula.realize_ex.mpr ⟨g,(realize_surjectiveGraph _ _ _ _ _).mpr hg'⟩
  obtain ⟨f,hf,hf'⟩ := hex.maximum ho.preorder (fun i => (v i).property)
  let u : Fin 3 → GroundName P := Fin.snoc v ⟨f,hf⟩
  have hu : Subtype.val ∘ u = Fin.snoc (Subtype.val ∘ v) f := Fin.comp_snoc _ _ _
  refine ⟨⟨f,hf⟩,?_⟩
  intro G hg hpg
  have h := (hg.truth ho.preorder φ u).mpr ⟨p,hpg,by rw [hu]; exact hf'⟩
  rw [show φ = surjectiveGraphF 2 1 0 from rfl,realize_surjectiveGraph] at h
  exact h

private theorem named_value (ho : forcingOrder P R b) (hp : belongs p P)
    (q f : GroundName P)
    (hf : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      surjectiveGraph (hg.interpret ho.preorder f) (hg.embed ho K)
        (hg.interpret ho.preorder q)) (i : M) (hi : belongs i K) :
    ∃ y, groundName P y ∧ groundForcedGraph P R p f.val (ho.check i).val y := by
  let v : Fin 2 → GroundName P := ![f,ho.check i]
  let φ : Code 3 := graphAtF 0 1 2
  have hex : groundForces P R φ.ex p (Subtype.val ∘ v) := by
    apply (groundForces_iff_generics ho.preorder hp φ.ex v).mpr
    intro G hg hpg
    obtain ⟨y,_,hy,_⟩ := (hf G hg hpg).1.2 _ ((hg.embed_mem ho i K).mpr hi)
    exact BoundedFormula.realize_ex.mpr ⟨y,(realize_graphAt _ _ _ _ _).mpr hy⟩
  obtain ⟨y,hy,hy'⟩ := hex.maximum ho.preorder (fun i => (v i).property)
  have he : Fin.snoc (Subtype.val ∘ v) y = ![f.val,(ho.check i).val,y] := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hy'
  exact ⟨y,hy,hy'⟩

private theorem small_name_countable (ho : forcingOrder P R b) (hp : belongs p P)
    (q m : GroundName P) (hm : groundForceMem P R p m.val q.val)
    (hk : groundForcedEmbeds P R p q.val (ho.check K).val) :
    ∃ Q' J, groundName P Q' ∧ groundForceEq P R p Q' q.val ∧
      groundChildren J Q' ∧ embeds J K ∧ ∀ y s, graphAt Q' y s → s = b := by
  obtain ⟨f,hf⟩ := named_surjection ho hp q m hm hk
  obtain ⟨F,hF,he⟩ := ho.value_names f (named_value ho hp q f hf)
  obtain ⟨J,hJ,_⟩ := hF.range
  have hj (y : M) (hy : belongs y J) : groundName P y := by
    obtain ⟨i,hi⟩ := (hJ y).mp hy
    exact (he i y hi).1
  obtain ⟨Q',hq,hj',h⟩ := ground_listing_name ho.2.2.2.1 hj
  refine ⟨Q',J,hq,?_,hj',(hF.onto hJ).reverse,fun _ _ e => ((h _ _).mp e).2⟩
  let q' : GroundName P := ⟨Q',hq⟩
  apply (groundForces_iff_generics ho.preorder hp (sameF (0 : Fin 2) 1) ![q',q]).mpr
  intro G hg hpg
  have eval (i y : M) (hiy : graphAt F i y) (hy : groundName P y) :
      graphAt (hg.interpret ho.preorder f) (hg.embed ho i)
        (hg.interpret ho.preorder ⟨y,hy⟩) := by
    let v : Fin 3 → GroundName P := ![f,ho.check i,⟨y,hy⟩]
    have hv : Subtype.val ∘ v = ![f.val,(ho.check i).val,y] := by
      funext j
      fin_cases j <;> rfl
    have h := (hg.truth ho.preorder (graphAtF (0 : Fin 3) 1 2) v).mpr
      ⟨p,hpg,by rw [hv]; exact (he i y hiy).2⟩
    rw [realize_graphAt] at h
    exact h
  have hs := hf G hg hpg
  change hg.interpret ho.preorder q' = hg.interpret ho.preorder q
  apply hg.extensional ho.preorder
  intro u
  rw [hg.belongs_iff_entry ho.preorder u q']
  constructor
  · rintro ⟨s,_,y,hys,rfl⟩
    obtain ⟨i,hi⟩ := (hJ y).mp ((h y s).mp hys).1
    exact hs.1.value ((hg.embed_mem ho i K).mpr (hF.domain hi))
      (eval i y hi (hq.child hys))
  · intro hu
    obtain ⟨a,ha,hau⟩ := hs.2 u hu
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho a K).mp ha
    obtain ⟨y,hy,_⟩ := hF.entry hi
    have hyb := (h y b).mpr ⟨(hJ y).mpr ⟨i,hy⟩,rfl⟩
    exact ⟨b,hg.top_mem ho,y,hyb,hs.1.single ((hg.embed_mem ho i K).mpr hi)
      hau (eval i y hy (hq.child hyb))⟩

end Countable

/-- The entire assertion is first order in M, including equality at p
and the size of the actual set of children. -/
def groundSmallNameF : language.Sentence :=
  allQ (allQ (allQ (allQ (allQ (allQ (allQ (allQ
    (impQ (forcingOrderF 0 1 2 ⊓ (belongsF 3 0 ⊓ (groundNameF 0 4 ⊓
      (groundNameF 0 5 ⊓ (groundForceMemF 0 1 3 5 4 ⊓
      (checkedNameF 0 2 6 7 ⊓ groundForcedEmbedsF 0 1 3 4 7))))))
      (exQ (exQ (groundNameF 0 8 ⊓ (groundForceEqF 0 1 3 8 4 ⊓
        (groundChildrenF 9 8 ⊓ (embedsF 9 6 ⊓
          allQ (allQ (impQ (graphAtF 8 10 11) (sameF 11 2)))))))))))))))))

theorem realize_groundSmallName (N : Type u) [language.Structure N] :
    (N ⊨ groundSmallNameF) ↔ ∀ P R b p Q m K k : N, forcingOrder P R b → belongs p P →
      groundName P Q → groundName P m → groundForceMem P R p m Q →
      checkedName P b K k → groundForcedEmbeds P R p Q k →
      ∃ Q' J, groundName P Q' ∧ groundForceEq P R p Q' Q ∧
        groundChildren J Q' ∧ embeds J K ∧ ∀ y s, graphAt Q' y s → s = b := by
  change BoundedFormula.Realize groundSmallNameF
    (default : Empty → N) (default : Fin 0 → N) ↔ _
  simp only [groundSmallNameF,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_imp,
    realize_forcingOrder,realize_belongs,realize_groundName,realize_groundForceMem,
    realize_checkedName,realize_groundForcedEmbeds,realize_groundForceEq,
    realize_groundChildren,realize_embeds,realize_graphAt,realize_same,and_imp]
  rfl

/-- No external countability hypothesis on M. The index K need not be
a cardinal, and equality is obtained at the given condition p. -/
theorem forcingOrder.small_name (ho : forcingOrder P R b) (hp : belongs p P)
    (hq : groundName P Q) (hm : groundName P m) (hmem : groundForceMem P R p m Q)
    (hk : groundForces P R (embedsF (0 : Fin 2) 1) p ![Q,(ho.check K).val]) :
    ∃ Q' J, groundName P Q' ∧ groundForceEq P R p Q' Q ∧
      groundChildren J Q' ∧ embeds J K ∧ ∀ y s, graphAt Q' y s → s = b := by
  have h : M ⊨ groundSmallNameF := by
    apply valid_of_countable_models ZFC.theory _ _ (inferInstance : M ⊨ ZFC.theory)
    intro N _ _ hN
    let : N ⊨ ZFC.theory := hN
    apply (realize_groundSmallName N).mpr
    intro A S c r D u W k hA hr hd hu hmem hc he
    obtain rfl := (hA.checked W).unique hc
    exact small_name_countable hA hr ⟨D,hd⟩ ⟨u,hu⟩ hmem he
  exact (realize_groundSmallName M).mp h P R b p Q m K _ ho hp hq hm hmem (ho.checked K) hk

theorem groundRegularOrder.small_name (ho : forcingOrder P R b)
    (hz : groundRegularOrder P R Q Z m)
    (hk : groundForces P R (embedsF (0 : Fin 2) 1) b ![Q,(ho.check K).val]) :
    ∃ Q' J, groundRegularOrder P R Q' Z m ∧ groundForceEq P R b Q' Q ∧
      groundChildren J Q' ∧ embeds J K := by
  obtain ⟨Q',J,hq,he,hj,hjK,_⟩ := ho.small_name ho.2.2.2.1 hz.1 hz.2.2.1
    (hz.greatest ho.preorder ho.2.2.2.1) hk
  refine ⟨Q',J,⟨hq,hz.2.1,hz.2.2.1,?_⟩,he,hj,hjK⟩
  intro p hp
  apply groundForces.transport ho.preorder hp (hz.2.2.2 p hp)
  · intro j
    fin_cases j
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
  · intro j
    fin_cases j
    · exact hq
    · exact hz.2.1
    · exact hz.2.2.1
  · intro j
    fin_cases j
    · exact he.symm.strengthen ho.preorder (ho.2.2.2.2 p hp)
    · exact groundForceEq.refl ho.preorder hp hz.2.1
    · exact groundForceEq.refl ho.preorder hp hz.2.2.1

end Michael.Internal
