module

public import Michael.Forcing.GroundDoubling

/-!
# Finite unions of internally countable sets

The embeddings, their ranges, and the final graph all belong to the base.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundUnionCode (A f g d x z : M) : Prop :=
  (belongs x A ∧ ∃ i, graphAt f x i ∧ graphAt d i z) ∨
    (¬ belongs x A ∧ ∃ i y, graphAt g x i ∧ graphAt d i y ∧ isSuccessor y z)

def groundUnionCodeF (A f g d x z : Fin n) : Code n :=
  (belongsF x A ⊓ exQ (graphAtF f.castSucc x.castSucc (Fin.last n) ⊓
    graphAtF d.castSucc (Fin.last n) z.castSucc)) ⊔
  (notQ (belongsF x A) ⊓ exQ (exQ
    (graphAtF g.castSucc.castSucc x.castSucc.castSucc (Fin.last n).castSucc ⊓
      (graphAtF d.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
        isSuccessorF (Fin.last (n+1)) z.castSucc.castSucc))))

theorem realize_groundUnionCode (A f g d x z : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUnionCodeF A f g d x z).Realize a v ↔
      groundUnionCode (v A) (v f) (v g) (v d) (v x) (v z) := by
  simp only [groundUnionCodeF,groundUnionCode,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_belongs,realize_graphAt,realize_isSuccessor,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {A B D w : M}

theorem embeds_union_omega (hw : omegaSet w) (ha : embeds A w) (hb : embeds B w)
    (hs : ∀ j, belongs j D → belongs j A ∨ belongs j B) : embeds D w := by
  obtain ⟨f,hf,hfi⟩ := ha
  obtain ⟨g,hg,hgi⟩ := hb
  obtain ⟨d,hd⟩ := ground_doubling hw
  have hdi := (hd.injective hw).2
  refine ground_injection D w (groundUnionCodeF 0 1 2 3 4 5) ![A,f,g,d]
    (groundUnionCode A f g d) (fun _ _ => realize_groundUnionCode _ _ _ _ _ _ _ _)
    ?_ ?_ ?_
  · intro x hx
    by_cases hxa : belongs x A
    · obtain ⟨i,hi,hxi,hu⟩ := hf.2 x hxa
      obtain ⟨z,_,hiz,hv⟩ := hd.1.2 i hi
      refine ⟨z,.inl ⟨hxa,i,hxi,hiz⟩,?_⟩
      intro z' hz'
      rcases hz' with ⟨_,j,hxj,hjz⟩ | ⟨hna,_⟩
      · exact hv z' (hu j hxj ▸ hjz)
      · exact (hna hxa).elim
    · have hxb := (hs x hx).resolve_left hxa
      obtain ⟨i,hi,hxi,hu⟩ := hg.2 x hxb
      obtain ⟨y,hy,hiy,hv⟩ := hd.1.2 i hi
      obtain ⟨z,_,hyz⟩ := hw.1.2 y hy
      refine ⟨z,.inr ⟨hxa,i,y,hxi,hiy,hyz⟩,?_⟩
      intro z' hz'
      rcases hz' with ⟨hxa',_⟩ | ⟨_,j,y',hxj,hjy',hyz'⟩
      · exact (hxa hxa').elim
      · obtain rfl := hu j hxj
        obtain rfl := hv y' hjy'
        exact hyz'.unique hyz
  · intro x hx z hz
    rcases hz with ⟨hxa,i,hxi,hiz⟩ | ⟨hxa,i,y,hxi,hiy,hyz⟩
    · exact hd.1.value (hf.value hxa hxi) hiz
    · have hy := hd.1.value (hg.value ((hs x hx).resolve_left hxa) hxi) hiy
      obtain ⟨z',hz',hyz'⟩ := hw.1.2 y hy
      exact (hyz'.unique hyz) ▸ hz'
  · intro x hx x' hx' z hz hz'
    rcases hz with ⟨hxa,i,hxi,hiz⟩ | ⟨hxa,i,y,hxi,hiy,hyz⟩
    · rcases hz' with ⟨hxa',j,hxj,hjz⟩ | ⟨hxa',j,y',hxj,hjy,hyz⟩
      · obtain rfl := hdi i j z ⟨hiz,hjz⟩
        exact hfi x x' _ ⟨hxi,hxj⟩
      · exact (hd.even_ne_odd hw (hf.value hxa hxi)
          (hg.value ((hs x' hx').resolve_left hxa') hxj) hiz hjy hyz rfl).elim
    · rcases hz' with ⟨hxa',j,hxj,hjz⟩ | ⟨hxa',j,y',hxj,hjy,hyz'⟩
      · exact (hd.even_ne_odd hw (hf.value hxa' hxj)
          (hg.value ((hs x hx).resolve_left hxa) hxi) hjz hiy hyz rfl).elim
      · have hiw := hg.value ((hs x hx).resolve_left hxa) hxi
        have hjw := hg.value ((hs x' hx').resolve_left hxa') hxj
        have he := hyz.injective (hw.member_ordinal (hd.1.value hiw hiy))
          (hw.member_ordinal (hd.1.value hjw hjy)) hyz'
        subst y'
        obtain rfl := hdi i j y ⟨hiy,hjy⟩
        exact hgi x x' _ ⟨hxi,hxj⟩

end Michael.Internal
