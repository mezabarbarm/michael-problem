module

public import Michael.Forcing.GroundRelativeLaverTableSelectors

/-! # Valid rows are dense, with a fixed selector in each row

The density argument is now about a preassigned row of the simultaneous
table, not about a dense set chosen after the hull or the generic.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}

variable [M ⊨ ZFC.theory] {B C D p : M}

theorem groundLaverIndex.request_cases (ho : forcingOrder P R t)
    (N : GroundName P) (hx : groundLaverIndex x f g E N.val) (w d A : M) :
    groundLaverRequest P R t w x d A ↔
      groundForces P R (groundSlalomF (0 : Fin 3) 1 2).not d
        (Subtype.val ∘ ![ho.check w,ho.check g,N]) ∨
      (groundSlalom w f A ∧ ∀ i V, graphAt A i V →
        groundLaverOldRowF.Realize default (Fin.snoc (Fin.snoc ![P,R,t,d,E,N.val,f] i) V)) := by
  let v : Fin 9 → M := ![P,R,t,w,f,E,N.val,(ho.check w).val,(ho.check g).val]
  let u : Fin 3 → GroundName P := ![ho.check w,ho.check g,N]
  have e₁ : Fin.snoc (Fin.snoc v d) A ∘ ![(7 : Fin 11),8,6] = Subtype.val ∘ u := by
    funext j; fin_cases j <;> rfl
  have e₂ (i V : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v d) A) i) V ∘
      ![(0 : Fin 13),1,2,9,5,6,4,11,12] = Fin.snoc (Fin.snoc ![P,R,t,d,E,N.val,f] i) V := by
    funext j; fin_cases j <;> rfl
  rw [hx.request_iff ho]
  change groundLaverTestF.Realize default (Fin.snoc (Fin.snoc v d) A) ↔ _
  simp only [groundLaverTestF,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
    allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundForces,
    realize_groundSlalom,realize_graphAt,realize_groundReindex,e₁,e₂]
  rfl

variable [Countable M]

theorem groundLaverTestRow.dense (hr : groundLaverTestRow P R t w x T J)
    (hl : groundLaver P R w) (ho : forcingOrder P R t) (h : groundLabelPackets w B E g C D)
    (hf : groundWidth w f)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (N : GroundName P) (hx : groundLaverIndex x f g E N.val) :
    groundDense P R T := by
  let u : Fin 3 → GroundName P := ![ho.check w,ho.check g,N]
  let φ : Code 3 := groundSlalomF 0 1 2
  refine ⟨fun d hd => ((hr.1 d).mp hd).1,?_⟩
  intro d hd
  by_cases hy : groundForces P R φ d (Subtype.val ∘ u)
  · obtain ⟨a,A,had,hA,hcov⟩ := hl.uniform_slalom_name ho hd h hf hsq N (by
      intro G hg hdG
      exact (realize_groundSlalom _ _ _ _ _).mp
        ((groundForces_iff_generics ho.preorder hd φ u).mp hy G hg hdG))
    have ha := (ho.2.1 _ _ had).1
    refine ⟨a,(hr.1 a).mpr ⟨ha,A,(hx.request_cases ho N w a A).mpr (.inr ⟨hA,?_⟩)⟩,had⟩
    intro i V hV
    obtain ⟨b,_,hb,_⟩ := hf.1.2 i (hA.1.domain hV)
    refine (ho.old_row_iff ha N E f i V).mpr ⟨⟨b,hb,hA.2 i V hV b hb⟩,?_⟩
    intro G hg haG T S y hTi hSi
    exact hcov G hg haG _ _ _ _ hTi hSi ((hg.embed_graph ho A i V).mpr hV) y
  · obtain ⟨a,ha,had,hneg⟩ := exists_ground_neg ho.preorder hd hy
    exact ⟨a,(hr.1 a).mpr ⟨ha,a,(hx.request_cases ho N w a a).mpr (.inl hneg)⟩,had⟩

theorem groundLaverTestRow.master (hr : groundLaverTestRow P R t w x T J)
    (ho : forcingOrder P R t) (N : GroundName P) (hx : groundLaverIndex x f g E N.val)
    (hd : groundDense P R T)
    (htu : belongs T U) (hclosed : ∀ d A, belongs d U → graphAt J d A → belongs A U)
    (hm : groundMasterOn P R U p) {G : Set M} (hg : GroundGeneric P R G) (hp : p ∈ G)
    (hy : groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder N)) :
    ∃ A, belongs A U ∧ groundSlalom w f A ∧
      ∀ i V S K, graphAt (hg.embed ho E) i V →
        graphAt (hg.interpret ho.preorder N) i S →
        graphAt (hg.embed ho A) i K → ∀ y, belongs y V → belongs y S → belongs y K := by
  let u : Fin 3 → GroundName P := ![ho.check w,ho.check g,N]
  let φ : Code 3 := groundSlalomF 0 1 2
  obtain ⟨d,hdg,hdu,hdt⟩ := hm.meet_test ho.preorder htu hd hg hp
  obtain ⟨A,hA,_⟩ := hr.2.1.entry hdt
  rcases (hx.request_cases ho N w d A).mp (hr.2.2 d A hA) with hneg | ⟨hs,he⟩
  · have hn := (groundForces_iff_generics ho.preorder (hg.domain hdg) φ.not u).mp hneg G hg hdg
    exact ((BoundedFormula.realize_not.mp hn) ((realize_groundSlalom _ _ _ _ _).mpr hy)).elim
  refine ⟨A,hclosed d A hdu hA,hs,?_⟩
  intro i V S K hV hS hK y
  obtain ⟨i,K,hK',rfl,rfl⟩ := (hg.graph_embed_iff ho A i K).mp hK
  exact ((ho.old_row_iff (hg.domain hdg) N E f i K).mp (he i K hK')).2 G hg hdg V S y hV hS

end Michael.Internal
