module

public import Michael.Forcing.GroundDecision

/-!
# Bounding possible values of ground decision tables

A chosen deciding condition for each different value gives an internal
antichain. Finite domains admit a simultaneous decision, by induction
over the natural numbers of the given structure.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R p A B W K w x q r y z D : M}

def groundPossibilities (R p B W x D : M) : Prop :=
  ∀ y, belongs y D ↔ ∃ q, groundDecision R p B W x q y

def groundPossibilitiesF (R p B W x D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (exQ (groundDecisionF (l R) (l p) (l B) (l W) (l x)
      (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundPossibilities (R p B W x D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPossibilitiesF R p B W x D).Realize a v ↔
      groundPossibilities (v R) (v p) (v B) (v W) (v x) (v D) := by
  simp only [groundPossibilitiesF,groundPossibilities,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    realize_groundDecision,realize_belongs,Fin.snoc_castSucc,Fin.snoc_last]

def groundDecidedAt (R p B W q x y : M) : Prop :=
  ∃ r, graphAt R q r ∧ groundDecision R p B W x r y

def groundDecidedAtF (R p B W q x y : Fin n) : Code n :=
  exQ (graphAtF R.castSucc q.castSucc (Fin.last n) ⊓
    groundDecisionF R.castSucc p.castSucc B.castSucc W.castSucc x.castSucc (Fin.last n) y.castSucc)

theorem realize_groundDecidedAt (R p B W q x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDecidedAtF R p B W q x y).Realize a v ↔
      groundDecidedAt (v R) (v p) (v B) (v W) (v q) (v x) (v y) := by
  simp only [groundDecidedAtF,groundDecidedAt,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundDecision,realize_graphAt,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem embeds.surjection (h : embeds A B) (ha : belongs x A) :
    ∃ g, surjectiveGraph g B A := by
  obtain ⟨f,hf,hi⟩ := h
  let r := fun y a => graphAt f a y ∨ ((¬∃ z, graphAt f z y) ∧ a = x)
  let φ : Code 4 := graphAtF 0 3 2 ⊔ (notQ (exQ (graphAtF 0 4 2)) ⊓ sameF 3 1)
  have hr (y a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![f,x] y) a) ↔ r y a := by
    simp only [φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_same]
    rfl
  obtain ⟨g,hg,he⟩ := ground_definable_function B A φ ![f,x] r hr (by
    intro y _
    by_cases h : ∃ z, graphAt f z y
    · obtain ⟨z,hz⟩ := h
      refine ⟨z,.inl hz,?_⟩
      rintro a (e|⟨hn,_⟩)
      · exact hi _ _ _ ⟨e,hz⟩
      · exact (hn ⟨z,hz⟩).elim
    · refine ⟨x,.inr ⟨h,rfl⟩,?_⟩
      rintro a (e|⟨_,e⟩)
      · exact (h ⟨a,e⟩).elim
      · exact e) (by
    rintro y _ a (e|⟨_,rfl⟩)
    · exact (show functionOn f A from ⟨B,hf⟩).domain e
    · exact ha)
  refine ⟨g,hg,fun a ha => ?_⟩
  obtain ⟨y,hy,hfy,_⟩ := hf.2 a ha
  exact ⟨y,hy,(he _ hy _).mpr (.inl hfy)⟩

theorem cardinalSet.no_embed (hb : cardinalSet B) (ha : belongs A B) : ¬embeds B A := by
  intro h
  obtain ⟨g,hg⟩ := h.surjection ha
  exact hb.2 A ha g hg

theorem ground_possibilities (R p B W x : M) : ∃! D, groundPossibilities R p B W x D := by
  obtain ⟨D,hD⟩ := ground_separate B (exQ (groundDecisionF 0 1 2 3 4 6 5)) ![R,p,B,W,x]
  simp only [exQ,BoundedFormula.realize_ex,realize_groundDecision] at hD
  have hd : groundPossibilities R p B W x D := by
    intro y
    refine (hD y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,h⟩ := h
    exact h.2.1
  exact ⟨D,hd,fun _ h' => extensionality fun y => (h' y).trans (hd y).symm⟩

theorem groundDecisionRow.small (h : groundDecisionRow R p B W x)
    (ho : preorderOn P R) (hc : groundChainBound P R K) (hd : groundPossibilities R p B W x D) :
    embeds D K := by
  let φ : Code 7 := groundDecisionF 0 1 2 3 4 6 5
  have hφ (y q : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,p,B,W,x] y) q) ↔
      groundDecision R p B W x q y := realize_groundDecision _ _ _ _ _ _ _ _ _
  obtain ⟨F,hF,he⟩ := ground_uniformize D φ ![R,p,B,W,x] (by
    intro y hy
    simp only [hφ]
    exact (hd y).mp hy)
  simp only [hφ] at he
  obtain ⟨T,hT,_⟩ := hF.range
  have ht := hF.onto hT
  have sub : isSubset T P := by
    intro q hq
    obtain ⟨y,_,hy⟩ := ht.2 q hq
    exact (ho.2.1 _ _ (he y q hy).1).1
  have hi : injectiveGraph F D T := by
    refine ⟨ht.1,?_⟩
    rintro y z q ⟨hy,hz⟩
    have hq := ho.1 q (sub q ((hT _).mpr ⟨y,hy⟩))
    exact h.1 _ _ _ _ (he y q hy) (he z q hz) ⟨q,hq,hq⟩
  refine (show embeds D T from ⟨F,hi⟩).trans (hc T ⟨sub,?_⟩)
  intro q hq r hr e
  obtain ⟨y,hy,hqy⟩ := ht.2 q hq
  obtain ⟨z,_,hrz⟩ := ht.2 r hr
  obtain rfl := h.1 _ _ _ _ (he y q hqy) (he z r hrz) e
  exact ht.1.single hy hqy hrz

theorem groundDecisionTable.union_bound (h : groundDecisionTable R p A B W)
    (ho : preorderOn P R) (hp : belongs p P) (hc : groundChainBound P R K)
    (hs : groundIndexSize K) (ha : embeds A K) (hu : groundDecisionOnto R p A B W) :
    embeds B K := by
  obtain ⟨V,F,hF,he⟩ := ground_function A (groundPossibilitiesF 0 1 2 3 4 5) ![R,p,B,W]
    (by
      intro x _
      simp only [realize_groundPossibilities]
      exact ground_possibilities R p B W x)
  simp only [realize_groundPossibilities] at he
  refine hs.union ha (show functionOn F A from ⟨V,hF.1⟩)
    (fun x hx D hD => (h x hx).small ho hc ((he x hx D).mp hD)) ?_
  intro y hy
  obtain ⟨x,r,hx,_,e⟩ := hu y hy p (ho.1 p hp)
  obtain ⟨D,_,hD,_⟩ := hF.1.2 x hx
  have hd : groundPossibilities R p B W x D := (he _ hx _).mp hD
  exact ⟨x,hx,D,hD,(hd y).mpr ⟨r,e⟩⟩

theorem groundDecisionTable.finite (h : groundDecisionTable R p A B W)
    (ho : preorderOn P R) (hp : belongs p P) (hw : omegaSet w) (ha : belongs A w) :
    ∃ q, graphAt R q p ∧ ∀ x, belongs x A → ∃ y, groundDecidedAt R p B W q x y := by
  let φ : Code 5 := impQ (groundDecisionTableF 0 1 4 2 3)
    (exQ (graphAtF 0 5 1 ⊓ allQ (impQ (belongsF 6 4)
      (exQ (groundDecidedAtF 0 1 2 3 5 6 7)))))
  have ih := ground_omega_induction hw φ ![R,p,B,W]
  simp only [φ,impQ,exQ,allQ,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_inf,realize_groundDecisionTable,
    realize_graphAt,realize_belongs,realize_groundDecidedAt] at ih
  apply ih _ _ A ha h
  · intro a he _
    exact ⟨p,ho.1 _ hp,fun x hx => (he x hx).elim⟩
  · intro a _ ih b hs hb
    obtain ⟨q,hq,hd⟩ := ih (fun x hx => hb x ((hs _).mpr (.inl hx)))
    obtain ⟨r,y,hr,e⟩ := (hb a ((hs _).mpr (.inr rfl))).2 q hq
    refine ⟨r,e.1,fun x hx => ?_⟩
    rcases (hs x).mp hx with hx | rfl
    · obtain ⟨z,s,hs,hz⟩ := hd x hx
      exact ⟨z,s,ho.2.2 _ _ _ hr hs,hz⟩
    · exact ⟨y,r,ho.1 _ (ho.2.1 _ _ hr).1,e⟩

theorem groundDecisionTable.finite_surjection (h : groundDecisionTable R p A B W)
    (ho : preorderOn P R) (hp : belongs p P) (hw : omegaSet w) (ha : belongs A w)
    (hu : groundDecisionOnto R p A B W) : ∃ f, surjectiveGraph f A B := by
  obtain ⟨q,hq,hd⟩ := h.finite ho hp hw ha
  obtain ⟨f,hf,he⟩ := ground_definable_function A B (groundDecidedAtF 0 1 2 3 4 5 6)
    ![R,p,B,W,q] (groundDecidedAt R p B W q) (fun _ _ => realize_groundDecidedAt _ _ _ _ _ _ _ _ _)
    (by
      intro x hx
      obtain ⟨y,r,hr,e⟩ := hd x hx
      refine ⟨y,⟨r,hr,e⟩,?_⟩
      rintro z ⟨s,hs,e'⟩
      exact (h x hx).1 _ _ _ _ e' e ⟨q,hs,hr⟩)
    (by rintro _ _ _ ⟨_,_,e⟩; exact e.2.1)
  refine ⟨f,hf,fun y hy => ?_⟩
  obtain ⟨x,r,hx,hr,e⟩ := hu y hy q hq
  obtain ⟨z,s,hs,e'⟩ := hd x hx
  obtain rfl := (h x hx).1 _ _ _ _ e e' ⟨r,ho.1 _ (ho.2.1 _ _ hr).1,ho.2.2 _ _ _ hr hs⟩
  exact ⟨x,hx,(he _ hx _).mpr ⟨s,hs,e'⟩⟩

end Michael.Internal
