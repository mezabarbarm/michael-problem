module

public import Michael.Forcing.GroundFactorComposition
public import Michael.Forcing.GroundImageCardinality
public import Michael.Forcing.GroundCountableUnion

/-!
# Reducing Laver tests to internally natural-number labels

We encode the union of the finite rows, not the possibly large ambient
alphabet.  The input and output tests have exactly the same conditions
and each row is carried by the same internal injection.  This is what
allows comparison of two extensions on old products only.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

variable {P R w p B W : M}

def groundDigitLaver (P R w : M) : Prop :=
  ∀ p, belongs p P → ∀ W, groundDecisionTable R p w w W → groundFiniteRows R p w w W →
    ∀ g, groundWidth w g → ∃ q, graphAt R q p ∧ groundThinRows R q w w W g

theorem groundDecisionTable.code_labels (ht : groundDecisionTable R p w B W)
    (ho : preorderOn P R) (hp : belongs p P) (hw : omegaSet w)
    (hfin : groundFiniteRows R p w B W) :
    ∃ D F V, injectiveGraph F D w ∧ groundDecisionTable R p w w V ∧
      ∀ q, graphAt R q p → ∀ i, belongs i w → ∀ X Y, groundPossibilities R q B W i X →
        groundPossibilities R q w V i Y → isSubset X D ∧ groundGraphImage F X Y := by
  obtain ⟨E,hE,he⟩ := ht.alphabet ho hp hfin
  obtain ⟨D,hD⟩ := ground_separate B (exQ (belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4))) ![w,E]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_graphAt] at hD
  change ∀ y, belongs y D ↔ belongs y B ∧ ∃ i, belongs i w ∧ ∃ X, graphAt E i X ∧ belongs y X at hD
  have mem (i d y) (hi : belongs i w) (hd : groundDecision R p B W i d y) : belongs y D := by
    obtain ⟨X,hX,_⟩ := hE.1.entry hi
    exact (hD y).mpr ⟨hd.2.1,i,hi,X,hX,(he i X hX y).mpr ⟨d,hd⟩⟩
  obtain ⟨F,hF⟩ := embeds_indexed_union_omega (D := D) hw (embeds.refl w) hE.1 (by
    intro i _ X hX
    obtain ⟨k,hk,hx⟩ := (hE.2 i X hX).2.1
    exact hx.weaken (hw.transitive k hk)) (fun y hy => ((hD y).mp hy).2)
  obtain ⟨A,hA,_⟩ := ground_product w w
  let φ : Code 8 := exQ (exQ (pairCodeF 7 8 9 ⊓ exQ
    (groundDecisionF 0 1 2 3 8 6 10 ⊓ graphAtF 4 10 9)))
  obtain ⟨V,hV⟩ := ground_graph P A φ ![R,p,B,W,F,w]
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_pairCode,realize_groundDecision,realize_graphAt] at hV
  change ∀ z, belongs z V ↔ ∃ d, belongs d P ∧ ∃ a, belongs a A ∧
    (∃ i t, pairCode a i t ∧ ∃ y, groundDecision R p B W i d y ∧ graphAt F y t) ∧ pairCode z d a at hV
  have eq (q i d t) (hqp : graphAt R q p) (hi : belongs i w) :
      groundDecision R q w V i d t ↔ ∃ y, groundDecision R q B W i d y ∧ graphAt F y t := by
    constructor
    · rintro ⟨hdq,_,a,ha,z,hz,hz'⟩
      obtain ⟨d',_,a',_,⟨j,u,ha',y,hy,hyt⟩,hz''⟩ := (hV _).mp hz
      obtain ⟨rfl,rfl⟩ := hz'.inj hz''
      obtain ⟨rfl,rfl⟩ := ha.inj ha'
      exact ⟨y,⟨hdq,hy.2⟩,hyt⟩
    · rintro ⟨y,hd,hyt⟩
      have hd' : groundDecision R p B W i d y := ⟨ho.2.2 _ _ _ hd.1 hqp,hd.2⟩
      have ht := hF.1.value (mem i d y hi hd') hyt
      obtain ⟨a,ha⟩ := pairCode_exists i t
      obtain ⟨z,hz⟩ := pairCode_exists d a
      exact ⟨hd.1,ht,a,ha,z,(hV _).mpr ⟨d,(ho.2.1 _ _ hd.1).1,a,
        (hA a).mpr ⟨i,hi,t,ht,ha⟩,⟨i,t,ha,y,hd',hyt⟩,hz⟩,hz⟩
  refine ⟨D,F,V,hF,?_,?_⟩
  · intro i hi
    constructor
    · intro d x r z hdx hrz hc
      obtain ⟨y,hd,hxy⟩ := (eq p i d x (ho.1 _ hp) hi).mp hdx
      obtain ⟨y',hr,hzy⟩ := (eq p i r z (ho.1 _ hp) hi).mp hrz
      obtain rfl := (ht i hi).1 d y r y' hd hr hc
      exact hF.1.single (mem i d y hi hd) hxy hzy
    · intro q hqp
      obtain ⟨r,y,hrq,hr⟩ := (ht i hi).2 _ hqp
      obtain ⟨z,_,hz,_⟩ := hF.1.2 y (mem i r y hi hr)
      exact ⟨r,z,hrq,(eq p i r z (ho.1 _ hp) hi).mpr ⟨y,hr,hz⟩⟩
  · intro q hqp i hi X Y hX hY
    constructor
    · intro y hy
      obtain ⟨d,hd⟩ := (hX _).mp hy
      exact mem i d y hi ⟨ho.2.2 _ _ _ hd.1 hqp,hd.2⟩
    · intro t
      constructor
      · intro h
        obtain ⟨d,hd⟩ := (hY _).mp h
        obtain ⟨y,hy,hyt⟩ := (eq q i d t hqp hi).mp hd
        exact ⟨y,(hX _).mpr ⟨d,hy⟩,hyt⟩
      · rintro ⟨y,hy,hyt⟩
        obtain ⟨d,hd⟩ := (hX _).mp hy
        exact (hY _).mpr ⟨d,(eq q i d t hqp hi).mpr ⟨y,hd,hyt⟩⟩

theorem groundDigitLaver.full (h : groundDigitLaver P R w)
    (ho : preorderOn P R) (hw : omegaSet w) : groundLaver P R w := by
  intro p hp B W ht hfin g hg
  obtain ⟨D,F,V,hF,hV,he⟩ := ht.code_labels ho hp hw hfin
  obtain ⟨q,hqp,hq⟩ := h p hp V hV (by
    intro i hi Y hY
    obtain ⟨X,hX,_⟩ := ground_possibilities R p B W i
    obtain ⟨hs,himg⟩ := he p (ho.1 p hp) i hi X Y hX hY
    obtain ⟨a,ha,hXa⟩ := hfin i hi X hX
    exact ⟨a,ha,(himg.embeds hF.1 hs).trans hXa⟩) g hg
  refine ⟨q,hqp,?_⟩
  intro i hi a ha X hX
  obtain ⟨Y,hY,_⟩ := ground_possibilities R q w V i
  obtain ⟨hs,himg⟩ := he q hqp i hi X Y hX hY
  have hxy : embeds X Y := by
    refine ground_injection X Y (graphAtF 0 1 2) ![F] (graphAt F)
      (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_ ?_
    · intro x hx
      obtain ⟨y,_,hy,hu⟩ := hF.1.2 x (hs x hx)
      exact ⟨y,hy,hu⟩
    · exact fun x hx y hy => (himg y).mpr ⟨x,hx,hy⟩
    · exact fun x _ y _ z hx hy => hF.2 x y z ⟨hx,hy⟩
  exact hxy.trans (hq i hi a ha Y hY)

end Michael.Internal
