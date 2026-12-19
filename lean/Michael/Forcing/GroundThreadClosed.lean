module

public import Michael.Forcing.GroundThread

/-! # Dense tests and the next request at a limit of an iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R S L π W F E U p a x b y D Y w A V κ C J : M}

def groundNextRequest (R L π F D Y : M) : Prop :=
  ∀ y, belongs y Y ↔ belongs y D ∧ ∃ a x b, graphAt F a x ∧
    graphAt L y x ∧ graphAt π y b ∧ graphAt R b a

def groundNextRequestF (R L π F D Y : Fin n) : Code n := groundReindex
  (allQ (iffQ (belongsF 6 5) (belongsF 6 4 ⊓ exQ (exQ (exQ
    (graphAtF 3 7 8 ⊓ (graphAtF 1 6 8 ⊓ (graphAtF 2 6 9 ⊓ graphAtF 0 9 7))))))))
  ![R,L,π,F,D,Y]

theorem realize_groundNextRequest (R L π F D Y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundNextRequestF R L π F D Y).Realize e v ↔
      groundNextRequest (v R) (v L) (v π) (v F) (v D) (v Y) := by
  simp only [groundNextRequestF,realize_groundReindex,groundNextRequest,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
  rfl

def groundStrongThread (P R S L π W U F : M) : Prop :=
  groundThread P R π W F ∧
  (∀ p, groundMasterOn P R U p → ∀ a x, graphAt R a p → graphAt F a x → belongs x U) ∧
  (∀ D, belongs D U → groundDense S L D → ∃ Y, belongs Y U ∧ groundNextRequest R L π F D Y)

def groundStrongThreadF (P R S L π W U F : Fin n) : Code n := groundReindex
  (groundThreadF 0 1 4 5 7 ⊓
  (allQ (impQ (groundMasterOnF 0 1 6 8) (allQ (allQ
    (impQ (graphAtF 1 9 8) (impQ (graphAtF 7 9 10) (belongsF 10 6)))))) ⊓
  allQ (impQ (belongsF 8 6) (impQ (groundDenseF 2 3 8)
    (exQ (belongsF 9 6 ⊓ groundNextRequestF 1 3 4 7 8 9))))))
  ![P,R,S,L,π,W,U,F]

theorem realize_groundStrongThread (P R S L π W U F : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStrongThreadF P R S L π W U F).Realize e v ↔
      groundStrongThread (v P) (v R) (v S) (v L) (v π) (v W) (v U) (v F) := by
  simp only [groundStrongThreadF,realize_groundReindex,groundStrongThread,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundThread,
    realize_groundMasterOn,realize_groundDense,realize_groundNextRequest]
  rfl

def groundThreadClosed (P R S L π U : M) : Prop :=
  ∀ W, belongs W U → isSubset W S →
    (∃ E, belongs E U ∧ groundGraphImage π W E) ∧
    (∃ F, belongs F U ∧ groundStrongThread P R S L π W U F)

def groundThreadClosedF (P R S L π U : Fin n) : Code n := groundReindex
  (allQ (impQ (belongsF 6 5) (impQ (isSubsetF 6 2)
    (exQ (belongsF 7 5 ⊓ groundGraphImageF 4 6 7) ⊓
      exQ (belongsF 7 5 ⊓ groundStrongThreadF 0 1 2 3 4 6 5 7)))))
  ![P,R,S,L,π,U]

theorem realize_groundThreadClosed (P R S L π U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundThreadClosedF P R S L π U).Realize e v ↔
      groundThreadClosed (v P) (v R) (v S) (v L) (v π) (v U) := by
  simp only [groundThreadClosedF,realize_groundReindex,groundThreadClosed,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,
    realize_groundGraphImage,realize_groundStrongThread]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_next_request (R L π F D : M) : ∃ Y, groundNextRequest R L π F D Y := by
  obtain ⟨Y,hY⟩ := ground_separate D (exQ (exQ (exQ (graphAtF 3 5 6 ⊓
    (graphAtF 1 4 6 ⊓ (graphAtF 2 4 7 ⊓ graphAtF 0 7 5)))))) ![R,L,π,F]
  refine ⟨Y,fun y => ?_⟩
  simp only [hY,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
  rfl

theorem groundNextRequest.predense (h : groundNextRequest R L π F D Y)
    (ho : preorderOn P R) (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) (hf : groundThread P R π W F) (hd : groundDense S L D)
    (hp : groundProjectedPredense R π W p) : groundProjectedPredense R π Y p := by
  intro a ha
  obtain ⟨q,x,hqa,hqx⟩ := hf.decides hp ha
  obtain ⟨c,hxc,hqc⟩ := hf.2.1 q x hqx
  obtain ⟨s,hsx,hsq⟩ := hπ.lift hxc hqc
  have hh : functionOn π S := ⟨P,hπ.graph⟩
  obtain ⟨y,hy,hys⟩ := hd.2 s (hh.domain hsq)
  obtain ⟨b,hyb,_⟩ := hh.entry (hd.1 _ hy)
  have hb := hπ.mono hyb hsq hys
  exact ⟨y,(h y).mpr ⟨hy,q,x,b,hqx,hl.2.2 _ _ _ hys hsx,hyb,hb⟩,b,hyb,b,ho.2.2 _ _ _ hb hqa,ho.1 b (ho.2.1 _ _ hb).1⟩

theorem groundHistoryParameters.threads (h : groundHistoryParameters κ C w J V A)
    (hw : omegaSet w) (ho : preorderOn P R) (hp : isSubset P V) (hs : isSubset S V)
    (hπ : functionGraph π S P) (L : M) :
    groundClosedSets w A (groundThreadClosed P R S L π) := by
  have c₁ := groundClosedSets.images hw A π
  have c₂ := groundClosedSets.choose hw A (groundThreadF 0 1 2 3 5) ![P,R,π]
    (fun W _ F => groundThread P R π W F) (fun _ _ _ => realize_groundThread _ _ _ _ _ _ _)
  have c₃ := groundClosedSets.binary hw A (groundThreadTestF 0 1 2 4) ![P,R]
    (fun F _ E => groundThreadTest P R F E) (fun _ _ _ => realize_groundThreadTest _ _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun a => (e a).trans (e' a).symm)
  have c₄ := groundClosedSets.choose hw A (graphAtF 0 1 2) (default : Fin 0 → M)
    graphAt (fun _ _ _ => realize_graphAt _ _ _ _ _)
  have c₅ := groundClosedSets.binary hw A (groundNextRequestF 0 1 2 3 4 5) ![R,L,π]
    (groundNextRequest R L π) (fun _ _ _ => realize_groundNextRequest _ _ _ _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun a => (e a).trans (e' a).symm)
  apply (c₁.and hw (c₂.and hw (c₃.and hw (c₄.and hw c₅)))).imp
  rintro U _ _ ⟨h₁,h₂,h₃,h₄,h₅⟩ W hwu hws
  obtain ⟨E,he,_⟩ := ground_graph_image hπ hws
  have hE := h.sets E (fun z e => hp z (he.subset hπ hws z e))
  refine ⟨⟨E,h₁ W hwu E hE he,he⟩,?_⟩
  obtain ⟨F,hF⟩ := ground_thread ho hπ hws
  have hfa := h.relations F (by
    intro z hz
    obtain ⟨a,ha,x,hx,he⟩ := hF.1 z hz
    exact ⟨a,hp _ ha,x,hs _ (hws _ hx),he⟩)
  obtain ⟨G,hg,hG⟩ := h₂ W hwu W hwu ⟨F,hfa,hF⟩
  refine ⟨G,hg,hG,?_,?_⟩
  · intro p hm a x hap hax
    obtain ⟨B,hB,hd⟩ := hG.test ho
    have hba := h.sets B (fun z hz => hp z (hd.1 _ hz))
    obtain ⟨d,hdu,hdb,r,hra,hrd⟩ := hm B (h₃ G hg G hg B hba hB) hd a hap
    rcases ((hB d).mp hdb).2 with ⟨y,hy⟩|hn
    · have hya := h.point y (hs _ (hws _ (hG.entry hy).2))
      obtain ⟨z,hzu,hz⟩ := h₄ G hg d hdu ⟨y,hya,hy⟩
      exact (hG.2.2.2.1 _ _ _ _ hax hz ⟨r,hra,hrd⟩).symm ▸ hzu
    · exact (hn ⟨a,x,hax,r,hrd,hra⟩).elim
  · intro D hd hD
    obtain ⟨Y,hy⟩ := ground_next_request R L π G D
    have hya := h.sets Y (fun z hz => hs z (hD.1 _ ((hy z).mp hz).1))
    exact ⟨Y,h₅ G hg D hd Y hya hy,hy⟩

end Michael.Internal
