module

public import Michael.Forcing.GroundRelativeLaverPredensityOrder

/-!
# One old family of names for quotient interpretations

For every old condition x below b a single name is chosen, valid over
every prefix generic containing the projection of x, simultaneously in
all presentations of that quotient. The family of choices itself is
internal, not an externally enumerated list of names.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {t x a D F : M} {ho : forcingOrder P R t}

structure groundWordNames (ho : forcingOrder P R t) (π S L w b B W D F : M) : Prop where
  dom : ∀ x, belongs x D ↔ graphAt L x b
  graph : functionOn F D
  name : ∀ x y, graphAt F x y → groundName P y
  read : ∀ x a, graphAt π x a → ∀ N : GroundName P, graphAt F x N.val →
    ∀ (G : Set M) (hg : GroundGeneric P R G), a ∈ G →
    ∀ Q' Z', GroundFactor hg ho π S L Q' Z' →
      groundRowWord (hg.embed ho w) Z' (hg.embed ho b) (hg.embed ho B)
        (hg.embed ho W) (hg.embed ho x) (hg.interpret ho.preorder N)

variable [Countable M]

theorem groundDecisionTable.word_names (ht : groundDecisionTable L b w B W)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L) (ho : forcingOrder P R t)
    (hw : omegaSet w) : ∃ D F, groundWordNames ho π S L w b B W D F := by
  obtain ⟨K,hK⟩ := hπ.order_name hl ho
  obtain ⟨D,hD⟩ := ground_separate S (graphAtF 0 2 1) ![L,b]
  simp only [realize_graphAt] at hD
  have hd : ∀ x, belongs x D ↔ graphAt L x b := fun x =>
    ⟨fun h => ((hD x).mp h).2, fun h => (hD x).mpr ⟨(hl.2.1 _ _ h).1,h⟩⟩
  let φ : Code 7 := groundRowWordF 0 1 2 3 4 5 6
  let u : Fin 9 → M := ![P,R,t,π,(ho.check w).val,K.val,(ho.check b).val,
    (ho.check B).val,(ho.check W).val]
  let ψ : Code 11 := groundNameF 0 10 ⊓ exQ (graphAtF 3 9 11 ⊓
    exQ (checkedNameF 0 2 9 12 ⊓ groundForcesF φ 0 1 11 ![4,5,6,7,8,12,10]))
  let v : M → Fin 6 → GroundName P := fun x =>
    ![ho.check w,K,ho.check b,ho.check B,ho.check W,ho.check x]
  have eq (x y : M) : ψ.Realize default (Fin.snoc (Fin.snoc u x) y) ↔
      groundName P y ∧ ∃ a, graphAt π x a ∧
        groundForces P R φ a (Fin.snoc (Subtype.val ∘ v x) y) := by
    simp only [ψ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundName,
      realize_graphAt,realize_checkedName,realize_groundForces]
    refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨d,hd,hd'⟩
      have e : checkedName P t x d := hd
      obtain rfl : d = (ho.check x).val := e.unique (ho.checked x)
      have he : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u x) y) a) (ho.check x).val ∘
          ![(4 : Fin 13),5,6,7,8,12,10] = Fin.snoc (Subtype.val ∘ v x) y := by
        funext i; fin_cases i <;> rfl
      rw [← he]
      exact hd'
    · intro h
      refine ⟨_,ho.checked x,?_⟩
      have he : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u x) y) a) (ho.check x).val ∘
          ![(4 : Fin 13),5,6,7,8,12,10] = Fin.snoc (Subtype.val ∘ v x) y := by
        funext i; fin_cases i <;> rfl
      rw [← he] at h
      exact h
  obtain ⟨F,hF,hF'⟩ := ground_uniformize D ψ u (by
    intro x hx
    have hxb := (hd x).mp hx
    obtain ⟨a,ha,hxa,_⟩ := hπ.graph.2 x (hl.2.1 _ _ hxb).1
    obtain ⟨N,hN⟩ := groundMaximum_generics ho.preorder ha φ (v x) (by
      intro G hg hag
      let _ := hg.zfc ho
      obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
      obtain ⟨V,hV⟩ := f.word ht hw (f.active.mpr ⟨a,hag,hxa⟩) hxb
      refine ⟨V,(realize_groundRowWord _ _ _ _ _ _ _ _ _).mpr ?_⟩
      exact hV.change_order (fun r s => (hK _ hg _ _ f r s).symm))
    refine ⟨N.val,(eq x N.val).mpr ⟨N.property,a,hxa,?_⟩⟩
    rw [← Fin.comp_snoc]
    apply (groundForces_iff_generics ho.preorder ha φ (Fin.snoc (v x) N)).mpr
    intro G hg hag
    rw [Fin.comp_snoc]
    exact hN G hg hag)
  refine ⟨D,F,hd,hF,fun x y hxy => ((eq x y).mp (hF' x y hxy)).1,?_⟩
  intro x a hxa N hxn G hg hag Q' Z' f
  let _ := hg.zfc ho
  obtain ⟨_,c,hxc,hc⟩ := (eq _ _).mp (hF' _ _ hxn)
  obtain rfl := (show functionOn π S from ⟨P,hπ.graph⟩).single hxa hxc
  have hforce := (hg.truth ho.preorder φ (Fin.snoc (v x) N)).mpr
    ⟨_,hag,by rw [Fin.comp_snoc]; exact hc⟩
  have hword : groundRowWord (hg.embed ho w) (hg.interpret ho.preorder K)
      (hg.embed ho b) (hg.embed ho B) (hg.embed ho W) (hg.embed ho x)
      (hg.interpret ho.preorder N) :=
    (realize_groundRowWord _ _ _ _ _ _ _ _ _).mp hforce
  exact hword.change_order (hK G hg Q' Z' f)

end Michael.Internal
