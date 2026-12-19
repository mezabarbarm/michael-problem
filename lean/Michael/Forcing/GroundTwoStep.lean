module

public import Michael.Forcing.GroundActiveGraph
public import Michael.Forcing.GroundProjection
public import Michael.Forcing.GroundFiberMasters

/-!
# An abstract successor of the internal iteration

The projection π records the prefix and the graph A chooses a name
for the new coordinate. The realization clause is local at a prefix.
Its conclusion keeps that prefix exactly fixed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R b S L π A Q Z m p a c s d y z x j W D : M}

structure groundTwoStep (P R S L Q Z m π A : M) : Prop where
  projection : GroundProjection π S L P R
  preorder : preorderOn S L
  order : groundRegularOrder P R Q Z m
  graph : functionOn A S
  name : ∀ s y, graphAt A s y → groundName P y
  mem : ∀ s y, graphAt A s y → ∀ p, belongs p P → groundForceMem P R p y Q
  compare : ∀ s d a c y z, graphAt π s a → graphAt π d c → graphAt A s y → graphAt A d z →
    (graphAt L s d ↔ graphAt R a c ∧ groundForcedGraph P R a Z y z)
  append : ∀ p x, groundForceMem P R p x Q → ∃ s y, graphAt π s p ∧
    graphAt A s y ∧ groundForceEq P R p y x

def groundHitBelow (L W s : M) : Prop :=
  ∀ d, graphAt L d s → ∃ x, belongs x W ∧ groundCompatible L d x

def groundHitBelowF (L W s : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  allQ (impQ (graphAtF L.castSucc (Fin.last n) s.castSucc)
    (exQ (belongsF (Fin.last (n+1)) (l W) ⊓
      groundCompatibleF (l L) (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundHitBelow (L W s : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundHitBelowF L W s).Realize a v ↔ groundHitBelow (v L) (v W) (v s) := by
  simp only [groundHitBelowF,groundHitBelow,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_groundCompatible,Fin.snoc_last,Fin.snoc_castSucc]

def groundProjectedPredense (R π W p : M) : Prop :=
  ∀ a, graphAt R a p → ∃ x, belongs x W ∧ ∃ c, graphAt π x c ∧ groundCompatible R a c

def groundProjectedPredenseF (R π W p : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let a := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let c := Fin.last (n+2)
  allQ (impQ (graphAtF R.castSucc (Fin.last n) p.castSucc)
    (exQ (belongsF (Fin.last (n+1)) W.castSucc.castSucc ⊓
      exQ (graphAtF (l π) x c ⊓ groundCompatibleF (l R) a c))))

theorem realize_groundProjectedPredense (R π W p : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundProjectedPredenseF R π W p).Realize a v ↔
      groundProjectedPredense (v R) (v π) (v W) (v p) := by
  simp only [groundProjectedPredenseF,groundProjectedPredense,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundCompatible,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundActiveGraph [M ⊨ ZFC.theory] (ho : forcingOrder P R b) (π A : M) (f : GroundName P) : Prop :=
  ∀ (G : Set M) (hg : GroundGeneric P R G) a y,
    graphAt (hg.interpret ho.preorder f) a y ↔ ∃ s p, graphAt π s p ∧ p ∈ G ∧
      a = hg.embed ho s ∧ ∃ z : GroundName P,
        graphAt A s z.val ∧ y = hg.interpret ho.preorder z

variable [M ⊨ ZFC.theory] {G : Set M} {ho : forcingOrder P R b} {f : GroundName P}

theorem groundProjectedPredense.meet (h : groundProjectedPredense R π W p)
    (hp : p ∈ G) (hg : GroundGeneric P R G) (hr : preorderOn P R) :
    ∃ s, belongs s W ∧ ∃ a ∈ G, graphAt π s a := by
  obtain ⟨D,hD⟩ := ground_separate P
    (exQ (belongsF 4 0 ⊓ exQ (graphAtF 1 4 5 ⊓ graphAtF 2 3 5))) ![W,π,R]
  have hd (q : M) : belongs q D ↔ belongs q P ∧ ∃ s, belongs s W ∧
      ∃ a, graphAt π s a ∧ graphAt R q a := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  obtain ⟨q,hq,hqD⟩ := hg.local_meet hr hp D (by
    intro a _ ha
    obtain ⟨s,hs,c,hc,q,hqa,hqc⟩ := h a ha
    exact ⟨q,hqa,(hd q).mpr ⟨(hr.2.1 _ _ hqa).1,s,hs,c,hc,hqc⟩⟩)
  obtain ⟨_,s,hs,a,ha,hqa⟩ := (hd q).mp hqD
  exact ⟨s,hs,a,hg.upward hq hqa,ha⟩

theorem GroundProjection.meet_below (h : GroundProjection π S L P R)
    (hr : preorderOn P R) (hl : preorderOn S L) (hs : graphAt π s p) (hg : GroundGeneric P R G) (hp : p ∈ G)
    (hd : groundDense S L D) :
    ∃ d, belongs d D ∧ graphAt L d s ∧ ∃ a ∈ G, graphAt π d a := by
  obtain ⟨W,hW⟩ := ground_separate D (graphAtF 0 2 1) ![L,s]
  have hw (d : M) : belongs d W ↔ belongs d D ∧ graphAt L d s := by
    simp only [hW,realize_graphAt]
    rfl
  have hpre : groundProjectedPredense R π W p := by
    intro q hq
    obtain ⟨u,hus,hu⟩ := h.lift hs hq
    have huS := (show functionOn π S from ⟨P,h.graph⟩).domain hu
    obtain ⟨d,hdD,hdu⟩ := hd.2 u huS
    obtain ⟨b,hb,hdb,_⟩ := h.graph.2 d (hd.1 _ hdD)
    exact ⟨d,(hw d).mpr ⟨hdD,hl.2.2 _ _ _ hdu hus⟩,b,hdb,b,h.mono hdb hu hdu,hr.1 _ hb⟩
  obtain ⟨d,hd,a,ha,hda⟩ := hpre.meet hp hg hr
  exact ⟨d,((hw d).mp hd).1,((hw d).mp hd).2,a,ha,hda⟩

theorem GroundGeneric.interpreted_graph (hg : GroundGeneric P R G)
    (hr : preorderOn P R) (Z x y : GroundName P) :
    graphAt (hg.interpret hr Z) (hg.interpret hr x) (hg.interpret hr y) ↔
      ∃ p ∈ G, groundForcedGraph P R p Z.val x.val y.val := by
  let v : Fin 3 → GroundName P := ![Z,x,y]
  have he : Subtype.val ∘ v = ![Z.val,x.val,y.val] := by funext i; fin_cases i <;> rfl
  have h := hg.truth hr (graphAtF (0 : Fin 3) 1 2) v
  rw [realize_graphAt,he] at h
  exact h

omit [M ⊨ ZFC.theory] in
theorem groundForcedGraph.strengthen (h : groundForcedGraph P R p Z x y)
    (hr : preorderOn P R) (ha : graphAt R a p) : groundForcedGraph P R a Z x y :=
  groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2) (v := ![Z,x,y]) h hr ha

end Michael.Internal
