module

public import Michael.Model.GroundSumRelativeLaver
public import Michael.Forcing.GroundRelativeLaverComposition
public import Michael.Forcing.GroundHistoryParameters

/-!
# Internal finite prefixes and propagation to successor stages

Induction is over the omega of the model, not over Lean's naturals.
No standardness of the model's finite ordinals is assumed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c T C κ K w W I i j H Z t F J : M}

theorem groundLayer.empty_laver (he : isEmptySet i) (h : groundLayer T C w i P R) :
    groundLaver P R w := by
  have hall {p q : M} (hp : belongs p P) (hq : belongs q P) : graphAt R p q :=
    (h.2.at_iff p q).mpr ⟨hp,hq,fun j hj => (he j hj).elim⟩
  intro p hp B V hd _ f hf
  refine ⟨p,hall hp hp,?_⟩
  intro k hk a ha D hD
  obtain ⟨r,y,hr,hy⟩ := (hd k hk).2 p (hall hp hp)
  have hs : singletonSet D y := by
    intro z
    constructor
    · intro hz
      obtain ⟨s,hs⟩ := (hD z).mp hz
      exact (hd k hk).1 _ _ _ _ hs hy ⟨p,
        hall hp ((h.2.at_iff _ _).mp hs.1).1,hall hp ((h.2.at_iff _ _).mp hr).1⟩
    · rintro rfl
      exact (hD _).mpr ⟨r,hy⟩
  exact hs.embed_nonempty (hf.2.1 k a ha)

variable [Countable M]

theorem groundSumIteration.successor_laver (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hi : belongs i κ) (hj : isSuccessor i j)
    (hf : groundPrefixStage H Z T C w i P R b F)
    (hg : groundPrefixStage H Z T C w j S L c J)
    (hm : groundMasterSupply P R w) (hl : groundLaver P R w) : groundLaver S L w := by
  have hκ := hs.second.cardinal.1
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  have hjκ : isSubset j κ := by
    intro a ha
    rcases (hj a).mp ha with ha|rfl
    · exact hκ.1 i hi _ ha
    · exact hi
  obtain ⟨π,hπ,_⟩ := ground_history_projection hg.histories hf.histories hij
  have hp := hπ.projection hs.omega hs.alphabet h.1 hjκ hij (hκ.member hi).1
    hg.histories hf.histories hg.relation hf.relation
  exact (h.successor_relative_laver hs hi hj hf hg hπ hm).compose hp
    hg.order.preorder hs.omega hl

theorem groundSumIteration.laver_layer_step (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (hi : belongs i κ) (hj : isSuccessor i j) (hjκ : belongs j κ)
    (ih : ∀ A B, groundLayer T C w i A B → groundLaver A B w)
    (hg : groundLayer T C w j S L) : groundLaver S L w := by
  obtain ⟨P,R,b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hi
  obtain ⟨S',L',c,J,hg'⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hjκ
  obtain ⟨rfl,rfl⟩ := hg.unique ⟨hg'.histories,hg'.relation⟩
  exact h.successor_laver hs hi hj hf hg'
    (hf.proj.masters h.2.2.2.2.2.preorder hf.onto hm) (ih P R ⟨hf.histories,hf.relation⟩)

theorem groundSumIteration.finite_laver (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (hi : belongs i w) (hg : groundLayer T C w i S L) : groundLaver S L w := by
  have hκ := hs.second.cardinal.1
  have hwκ : isSubset w κ :=
    fun x hx => hκ.1 K (hs.second.above hs.first.cardinal.1) x
      (hs.first.cardinal.1.1 w (hs.first.above hs.omega.ordinal) x hx)
  let φ : Code 4 := allQ (allQ (impQ (groundLayerF 0 1 2 3 4 5) (groundLaverF 4 5 2)))
  have hh (x : M) : φ.Realize default (Fin.snoc ![T,C,w] x) ↔
      ∀ A B, groundLayer T C w x A B → groundLaver A B w := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_groundLayer,realize_groundLaver]
    rfl
  have hInd := ground_omega_induction hs.omega φ ![T,C,w]
    (fun x hx => (hh x).mpr (fun _ _ hx' => hx'.empty_laver hx))
    (fun x hx ih y hy => (hh y).mpr (by
      obtain ⟨z,hz,he⟩ := hs.omega.1.2 x hx
      obtain rfl := hy.unique he
      exact fun _ _ ha => h.laver_layer_step hs hm (hwκ x hx) hy (hwκ _ hz) ((hh x).mp ih) ha))
  exact (hh i).mp (hInd i hi) S L hg

end Michael.Internal
