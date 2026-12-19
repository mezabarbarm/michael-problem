module

public import Michael.Model.GroundQuotientBook

/-! # Locate the first failure in a fixed genuine prefix extension -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundQuotientView (S L π H Q Z : M) : Prop :=
  (∀ u, belongs u Q ↔ belongs u S ∧ ∃ p, graphAt π u p ∧ belongs p H) ∧
  ∀ u v, graphAt Z u v ↔ belongs u Q ∧ belongs v Q ∧ graphAt L u v

private def quotientViewF (S L π H Q Z : Fin n) : Code n :=
  let u := Fin.last n
  let t := Fin.last (n+1)
  let l := fun k : Fin n => k.castSucc.castSucc
  allQ (iffQ (belongsF u Q.castSucc) (belongsF u S.castSucc ⊓
    exQ (graphAtF (l π) u.castSucc t ⊓ belongsF t (l H)))) ⊓
  allQ (allQ (iffQ (graphAtF (l Z) u.castSucc t)
    (belongsF u.castSucc (l Q) ⊓ (belongsF t (l Q) ⊓ graphAtF (l L) u.castSucc t))))

private theorem realize_quotientView (S L π H Q Z : Fin n) (v : Fin n → M) :
    (quotientViewF S L π H Q Z).Realize default v ↔
      groundQuotientView (v S) (v L) (v π) (v H) (v Q) (v Z) := by
  simp only [quotientViewF,groundQuotientView,allQ,exQ,iffQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_imp,BoundedFormula.realize_iff,realize_belongs,realize_graphAt,Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]
variable {P R b S L π w : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z H : hg.Extension ho.preorder}

theorem GroundFactor.of_view (h : GroundProjection π S L P R) (hL : preorderOn S L)
    (hH : ∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p)
    (hv : groundQuotientView (hg.embed ho S) (hg.embed ho L) (hg.embed ho π) H Q Z) :
    GroundFactor hg ho π S L Q Z := by
  refine ⟨h,hL,fun u => ?_,fun u v => hv.2 u v⟩
  rw [hv.1]
  constructor
  · rintro ⟨_,v,hu,hv⟩
    obtain ⟨s,p,hsp,rfl,rfl⟩ := (hg.graph_embed_iff ho π _ _).mp hu
    obtain ⟨q,hq,eq⟩ := (hH _).mp hv
    exact ⟨s,p,hsp,(hg.embed_injective ho eq).symm ▸ hq,rfl⟩
  · rintro ⟨s,p,hsp,hp,rfl⟩
    exact ⟨(hg.embed_mem ho s S).mpr ((show functionOn π S from ⟨P,h.graph⟩).domain hsp),
      _,(hg.embed_graph ho π s p).mpr hsp,(hH _).mpr ⟨p,hp,rfl⟩⟩

theorem GroundFactor.view (h : GroundFactor hg ho π S L Q Z)
    (hH : ∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p) :
    groundQuotientView (hg.embed ho S) (hg.embed ho L) (hg.embed ho π) H Q Z := by
  refine ⟨fun u => ?_,fun u v => h.rel u v⟩
  rw [h.carrier]
  constructor
  · rintro ⟨s,p,hsp,hp,rfl⟩
    exact ⟨(hg.embed_mem ho s S).mpr ((show functionOn π S from ⟨P,h.projection.graph⟩).domain hsp),
      _,(hg.embed_graph ho π s p).mpr hsp,(hH _).mpr ⟨p,hp,rfl⟩⟩
  · rintro ⟨_,v,hu,hv⟩
    obtain ⟨s,p,hsp,rfl,rfl⟩ := (hg.graph_embed_iff ho π _ _).mp hu
    obtain ⟨q,hq,eq⟩ := (hH _).mp hv
    exact ⟨s,p,hsp,(hg.embed_injective ho eq).symm ▸ hq,rfl⟩

private def badViewF : Code 4 :=
  exQ (exQ (exQ (exQ (exQ (exQ (exQ
    (graphAtF 0 3 4 ⊓ (pairCodeF 4 5 6 ⊓ (pairCodeF 6 7 8 ⊓
      (quotientViewF 5 7 8 1 9 10 ⊓ notQ (groundLaverF 9 10 2)))))))))))

private theorem realize_badView (v : Fin 4 → M) :
    badViewF.Realize default v ↔ ∃ z S d L π Q Z, graphAt (v 0) (v 3) z ∧
      pairCode z S d ∧ pairCode d L π ∧ groundQuotientView S L π (v 1) Q Z ∧
      ¬groundLaver Q Z (v 2) := by
  simp only [badViewF,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_graphAt,realize_pairCode,realize_quotientView,realize_groundLaver]
  rfl

variable {T C κ K γ δ I W : M}
variable (hg ho)

theorem GroundGeneric.first_bad_tail
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hγ : groundLayer T C w γ P R) (hγo : ordinalSet γ)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ)
    (hex : ∃ β, isSubset β δ ∧ ordinalSet β ∧ isSubset γ β ∧
      ∃ S L π Q Z, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
        GroundFactor hg ho π S L Q Z ∧ ¬ groundLaver Q Z (hg.embed ho w)) :
    ∃ β, isSubset β δ ∧ ordinalSet β ∧ isSubset γ β ∧
      (∃ S L π Q Z, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
        GroundFactor hg ho π S L Q Z ∧ ¬ groundLaver Q Z (hg.embed ho w)) ∧
      ∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S P γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  let _ := hg.zfc ho
  obtain ⟨D,F,hD,hF,hbook⟩ := ground_tail_book hs ht hγ hδ hδκ
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  obtain ⟨E,hE⟩ := ground_separate (hg.embed ho D) badViewF ![hg.embed ho F,J,hg.embed ho w]
  have hE' (i : hg.Extension ho.preorder) : belongs i E ↔ belongs i (hg.embed ho D) ∧
      ∃ z S d L π Q Z, graphAt (hg.embed ho F) i z ∧ pairCode z S d ∧ pairCode d L π ∧
        groundQuotientView S L π J Q Z ∧ ¬groundLaver Q Z (hg.embed ho w) := by
    rw [hE,realize_badView]
    rfl
  have hv (β : M) : belongs (hg.embed ho β) E ↔ belongs β D ∧
      ∃ S L π Q Z, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
        GroundFactor hg ho π S L Q Z ∧ ¬ groundLaver Q Z (hg.embed ho w) := by
    constructor
    · rintro hb
      obtain ⟨hβ,z,S,d,L,π,Q,Z,hz,hzd,hdπ,hview,hn⟩ := (hE' _).mp hb
      have hβD := (hg.embed_mem ho β D).mp hβ
      obtain ⟨β',y,hy,eq,rfl⟩ := (hg.graph_embed_iff ho F _ _).mp hz
      obtain rfl := hg.embed_injective ho eq
      obtain ⟨S',L',π',d',hl,hπ,hd',hy'⟩ := (hbook β hβD y).mp hy
      obtain ⟨rfl,rfl⟩ := hzd.inj ((hg.embed_pair ho y S' d').mpr hy')
      obtain ⟨rfl,rfl⟩ := hdπ.inj ((hg.embed_pair ho d' L' π').mpr hd')
      have ⟨hβδ,hβord,hγβ⟩ := (hD _).mp hβD
      have hβκ : isSubset β κ := fun x hx => hδκ x (hβδ x hx)
      obtain ⟨A,B,c,hA,hB,_,ho'⟩ := ht.order hs.alphabet hβκ hβord.1
      obtain ⟨rfl,rfl⟩ := hl.unique ⟨hA,hB⟩
      have hπ' := hπ.projection hs.omega hs.alphabet ht hβκ hγβ
        hγo.1 hl.1 hγ.1 hl.2 hγ.2
      exact ⟨hβD,_,_,_,Q,Z,hl,hπ,GroundFactor.of_view hπ' ho'.preorder hJ hview,hn⟩
    · rintro ⟨hβ,S,L,π,Q,Z,hl,hπ,hf,hn⟩
      obtain ⟨d,hd⟩ := pairCode_exists L π
      obtain ⟨z,hz⟩ := pairCode_exists S d
      have he := (hbook β hβ z).mpr ⟨S,L,π,d,hl,hπ,hd,hz⟩
      exact (hE' _).mpr ⟨(hg.embed_mem ho _ _).mpr hβ,
        _,_,_,_,_,Q,Z,(hg.embed_graph ho _ _ _).mpr he,
        (hg.embed_pair ho z S d).mpr hz,(hg.embed_pair ho d L π).mpr hd,hf.view hJ,hn⟩
  have hne : ∃ b, belongs b E := by
    obtain ⟨β,hβ,hβo,hγβ,hbad⟩ := hex
    exact ⟨_,(hv β).mpr ⟨(hD β).mpr ⟨hβ,hβo,hγβ⟩,hbad⟩⟩
  obtain ⟨i,hi,hmin⟩ := ground_minimal hne
  obtain ⟨β,hβD,rfl⟩ := (hg.belongs_embed_iff ho i D).mp ((hE' i).mp hi).1
  have ⟨hβδ,hβo,hγβ⟩ := (hD β).mp hβD
  refine ⟨β,hβδ,hβo,hγβ,((hv β).mp hi).2,?_⟩
  intro i hi' hγi S L π Q Z hl hp hf
  by_contra hn
  have hiD := (hD i).mpr ⟨fun x hx => hβδ x (hβo.1 i hi' x hx),hβo.member hi',hγi⟩
  exact hmin _ ((hg.embed_mem ho i β).mpr hi') ((hv i).mpr ⟨hiD,S,L,π,Q,Z,hl,hp,hf,hn⟩)

end Michael.Internal
