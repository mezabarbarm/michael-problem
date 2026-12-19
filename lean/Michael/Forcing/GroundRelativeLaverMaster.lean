module

public import Michael.Forcing.GroundRelativeLaverUniform
public import Michael.Forcing.GroundClosedDecisions

/-!
# The dense test for one slalom name and its transfer by a master

Construct an internal dense set and an internal graph selecting a
witness on this set. A master for a hull containing the test and closed
under this graph supplies an old slalom *in that hull*. The name need
not be forced to be a slalom by the top condition.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p q w B E g f C D U : M} {G : Set M}

theorem groundMasterOn.meet_test (hm : groundMasterOn P R U p)
    (ho : preorderOn P R) (hd : belongs D U) (hD : groundDense P R D)
    (hg : GroundGeneric P R G) (hp : p ∈ G) :
    ∃ d ∈ G, belongs d U ∧ belongs d D := by
  obtain ⟨T,hT⟩ := ground_separate P
    (exQ (belongsF 4 0 ⊓ (belongsF 4 1 ⊓ graphAtF 2 3 4))) ![U,D,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt] at hT
  change ∀ r, belongs r T ↔ belongs r P ∧ ∃ d, belongs d U ∧ belongs d D ∧ graphAt R r d at hT
  obtain ⟨r,hr,hrT⟩ := hg.local_meet ho hp T (by
    intro s _ hs
    obtain ⟨d,hdu,hdd,r,hrs,hrd⟩ := hm D hd hD s hs
    exact ⟨r,hrs,(hT r).mpr ⟨(ho.2.1 _ _ hrs).1,d,hdu,hdd,hrd⟩⟩)
  obtain ⟨_,d,hdU,hdD,hrd⟩ := (hT r).mp hrT
  exact ⟨d,hg.upward hr hrd,hdU,hdD⟩

/-- P,R,t,w,f,E,Y,check w,check g,d,A. -/
def groundLaverTestF : Code 11 :=
  groundForcesF (notQ (groundSlalomF (0 : Fin 3) 1 2)) 0 1 9 ![7,8,6] ⊔
    (groundSlalomF 3 4 10 ⊓ allQ (allQ (impQ (graphAtF 10 11 12)
      (groundReindex groundLaverOldRowF ![0,1,2,9,5,6,4,11,12]))))

variable [Countable M]

set_option maxHeartbeats 400000 in
theorem groundLaver.master_test (hl : groundLaver P R w)
    (ho : forcingOrder P R t) (h : groundLabelPackets w B E g C D)
    (hf : groundWidth w f)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (Y : GroundName P) :
    ∃ T J, groundDense P R T ∧ functionOn J T ∧
      ∀ U p, belongs T U → (∀ d A, belongs d U → graphAt J d A → belongs A U) →
        groundMasterOn P R U p → ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
          groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder Y) →
            ∃ A, belongs A U ∧ groundSlalom w f A ∧
              ∀ i V S K, graphAt (hg.embed ho E) i V →
                graphAt (hg.interpret ho.preorder Y) i S →
                graphAt (hg.embed ho A) i K → ∀ y, belongs y V → belongs y S → belongs y K := by
  let v : Fin 9 → M := ![P,R,t,w,f,E,Y.val,(ho.check w).val,(ho.check g).val]
  let u : Fin 3 → GroundName P := ![ho.check w,ho.check g,Y]
  let φ : Code 3 := groundSlalomF 0 1 2
  have e₁ (d A : M) : Fin.snoc (Fin.snoc v d) A ∘ ![(7 : Fin 11),8,6] = Subtype.val ∘ u := by
    funext j; fin_cases j <;> rfl
  have e₂ (d A i V : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v d) A) i) V ∘
      ![(0 : Fin 13),1,2,9,5,6,4,11,12] = Fin.snoc (Fin.snoc ![P,R,t,d,E,Y.val,f] i) V := by
    funext j; fin_cases j <;> rfl
  have eq (d A : M) : groundLaverTestF.Realize default (Fin.snoc (Fin.snoc v d) A) ↔
      groundForces P R φ.not d (Subtype.val ∘ u) ∨
        (groundSlalom w f A ∧ ∀ i V, graphAt A i V →
          groundLaverOldRowF.Realize default (Fin.snoc (Fin.snoc ![P,R,t,d,E,Y.val,f] i) V)) := by
    simp only [groundLaverTestF,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
      allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundForces,
      realize_groundSlalom,realize_graphAt,realize_groundReindex,e₁,e₂]
    rfl
  obtain ⟨T,hT⟩ := ground_separate P (exQ groundLaverTestF) v
  simp only [exQ,BoundedFormula.realize_ex] at hT
  have hd : groundDense P R T := by
    refine ⟨fun x hx => ((hT x).mp hx).1,?_⟩
    intro d hd
    by_cases hy : groundForces P R φ d (Subtype.val ∘ u)
    · obtain ⟨a,A,had,hA,hcov⟩ := hl.uniform_slalom_name ho hd h hf hsq Y (by
        intro G hg hdG
        exact (realize_groundSlalom _ _ _ _ _).mp
          ((groundForces_iff_generics ho.preorder hd φ u).mp hy G hg hdG))
      have ha := (ho.2.1 _ _ had).1
      refine ⟨a,(hT a).mpr ⟨ha,A,(eq a A).mpr (.inr ⟨hA,?_⟩)⟩,had⟩
      intro i V hV
      obtain ⟨b,_,hb,_⟩ := hf.1.2 i (hA.1.domain hV)
      refine (ho.old_row_iff ha Y E f i V).mpr ⟨⟨b,hb,hA.2 i V hV b hb⟩,?_⟩
      intro G hg haG T S y hTi hSi
      exact hcov G hg haG _ _ _ _ hTi hSi ((hg.embed_graph ho A i V).mpr hV) y
    · obtain ⟨a,ha,had,hneg⟩ := exists_ground_neg ho.preorder hd hy
      exact ⟨a,(hT a).mpr ⟨ha,a,(eq a a).mpr (.inl hneg)⟩,had⟩
  obtain ⟨J,hJ,hchoice⟩ := ground_uniformize T groundLaverTestF v
    (fun d hd => ((hT d).mp hd).2)
  refine ⟨T,J,hd,hJ,?_⟩
  intro U p htu hclosed hm G hg hp hy
  obtain ⟨d,hdg,hdu,hdt⟩ := hm.meet_test ho.preorder htu hd hg hp
  obtain ⟨A,hA,_⟩ := hJ.entry hdt
  rcases (eq d A).mp (hchoice d A hA) with hneg | ⟨hs,he⟩
  · have hn := (groundForces_iff_generics ho.preorder (hg.domain hdg) φ.not u).mp hneg G hg hdg
    exact ((BoundedFormula.realize_not.mp hn) ((realize_groundSlalom _ _ _ _ _).mpr hy)).elim
  refine ⟨A,hclosed d A hdu hA,hs,?_⟩
  intro i V S K hV hS hK y
  obtain ⟨i,K,hK',rfl,rfl⟩ := (hg.graph_embed_iff ho A i K).mp hK
  exact ((ho.old_row_iff (hg.domain hdg) Y E f i K).mp (he i K hK')).2 G hg hdg V S y hV hS

end Michael.Internal
