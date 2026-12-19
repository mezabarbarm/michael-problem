module

public import Michael.Forcing.GroundRelativeLaverFusion

/-!
# A single old slalom covering a named slalom

Rowwise bounds chosen externally do not suffice for a countable-hull
argument. Code the forcing relation for the inclusion at i and use
internal Collection and Choice. The resulting A is one old set. The
same condition works for *every* row and every generic through it.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t p q w B E g f C D i V H : M}

/-- E(i) ∩ Y(i) ⊆ V, with the row parameter i left free. -/
def groundLaverRowInclusionF : Code 4 :=
  allQ (allQ (allQ (impQ (graphAtF 0 2 4) (impQ (graphAtF 1 2 5)
    (impQ (belongsF 6 4) (impQ (belongsF 6 5) (belongsF 6 3)))))))

/-- Parameters P, R, t, q, E, Y, f, i, V. -/
def groundLaverOldRowF : Code 9 :=
  exQ (graphAtF 6 7 9 ⊓ (embedsF 8 9 ⊓ exQ (checkedNameF 0 2 4 10 ⊓
    exQ (checkedNameF 0 2 7 11 ⊓ exQ (checkedNameF 0 2 8 12 ⊓
      groundForcesF groundLaverRowInclusionF 0 1 3 ![10,5,11,12])))))

set_option maxHeartbeats 210000 in
theorem forcingOrder.old_row_iff (ho : forcingOrder P R t)
    (hq : belongs q P) (Y : GroundName P) (E f i V : M) :
    groundLaverOldRowF.Realize default
        (Fin.snoc (Fin.snoc ![P,R,t,q,E,Y.val,f] i) V) ↔
      (∃ a, graphAt f i a ∧ embeds V a) ∧
        ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
          ∀ T S y, graphAt (hg.embed ho E) (hg.embed ho i) T →
            graphAt (hg.interpret ho.preorder Y) (hg.embed ho i) S →
            belongs y T → belongs y S → belongs y (hg.embed ho V) := by
  let u : Fin 4 → GroundName P := ![ho.check E,Y,ho.check i,ho.check V]
  have hv : Subtype.val ∘ u = ![(ho.check E).val,Y.val,(ho.check i).val,(ho.check V).val] := by
    funext j; fin_cases j <;> rfl
  have he := groundForces_iff_generics ho.preorder hq groundLaverRowInclusionF u
  rw [hv] at he
  have he' : groundForces P R groundLaverRowInclusionF q
      ![(ho.check E).val,Y.val,(ho.check i).val,(ho.check V).val] ↔
      ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
        ∀ T S y, graphAt (hg.embed ho E) (hg.embed ho i) T →
          graphAt (hg.interpret ho.preorder Y) (hg.embed ho i) S →
          belongs y T → belongs y S → belongs y (hg.embed ho V) := by
    refine he.trans ?_
    simp only [groundLaverRowInclusionF,allQ,impQ,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_graphAt,realize_belongs]
    rfl
  rw [← he']
  have hv' (a e j r : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc ![P,R,t,q,E,Y.val,f] i) V) a) e) j) r ∘
        ![(10 : Fin 13),5,11,12] = ![e,Y.val,j,r] := by
    funext z; fin_cases z <;> rfl
  simp only [groundLaverOldRowF,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_embeds,realize_checkedName,realize_groundForces,hv']
  change (∃ a, graphAt f i a ∧ embeds V a ∧ ∃ e, checkedName P t E e ∧
      ∃ j, checkedName P t i j ∧ ∃ r, checkedName P t V r ∧
        groundForces P R groundLaverRowInclusionF q ![e,Y.val,j,r]) ↔ _
  constructor
  · rintro ⟨a,ha,hV,e,he,j,hj,r,hr,h⟩
    rw [he.unique (ho.checked E),hj.unique (ho.checked i),hr.unique (ho.checked V)] at h
    exact ⟨⟨a,ha,hV⟩,h⟩
  · rintro ⟨⟨a,ha,hV⟩,h⟩
    exact ⟨a,ha,hV,_,ho.checked E,_,ho.checked i,_,ho.checked V,h⟩

theorem groundLaver.uniform_slalom_name (hl : groundLaver P R w)
    (ho : forcingOrder P R t) (hp : belongs p P) (h : groundLabelPackets w B E g C D)
    (hf : groundWidth w f)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (Y : GroundName P)
    (hy : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder Y)) :
    ∃ q A, graphAt R q p ∧ groundSlalom w f A ∧
      ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
        ∀ i T S V, graphAt (hg.embed ho E) i T →
          graphAt (hg.interpret ho.preorder Y) i S →
          graphAt (hg.embed ho A) i V → ∀ y, belongs y T → belongs y S → belongs y V := by
  obtain ⟨q,hq,hthin⟩ := hl.thin_slalom_name ho hp h hsq Y hy
  have hqP := (ho.2.1 _ _ hq).1
  obtain ⟨A,hA,he⟩ := ground_uniformize w groundLaverOldRowF ![P,R,t,q,E,Y.val,f] (by
    intro i hi
    obtain ⟨a,_,ha,_⟩ := hf.1.2 i hi
    obtain ⟨V,hV,hcov⟩ := hthin i hi a ha
    refine ⟨V,(ho.old_row_iff hqP Y E f i V).mpr ⟨⟨a,ha,hV⟩,?_⟩⟩
    intro G hg hqg T S y hT hS hyT hyS
    let _ := hg.zfc ho
    obtain ⟨j,T,hT',hej,rfl⟩ := (hg.graph_embed_iff ho E _ T).mp hT
    obtain rfl := hg.embed_injective ho hej
    obtain ⟨y,hyT',rfl⟩ := (hg.belongs_embed_iff ho y T).mp hyT
    refine (hg.embed_mem ho y V).mpr (hcov G hg hqg T y hT' hyT' ?_)
    intro S' hS'
    have hsl := hy G hg (hg.upward hqg hq)
    obtain rfl := hsl.1.single hS hS'
    exact hyS)
  refine ⟨q,A,hq,⟨hA,?_⟩,?_⟩
  · intro i V hV a ha
    obtain ⟨a',ha',hb⟩ := ((ho.old_row_iff hqP Y E f i V).mp (he i V hV)).1
    obtain rfl := hf.1.single (hA.domain hV) ha ha'
    exact hb
  · intro G hg hqg i T S V hT hS hV y hyT hyS
    obtain ⟨i,V,hV',rfl,rfl⟩ := (hg.graph_embed_iff ho A i V).mp hV
    exact ((ho.old_row_iff hqP Y E f i V).mp (he i V hV')).2 G hg hqg T S y hT hS hyT hyS

end Michael.Internal
