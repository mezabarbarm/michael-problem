module

public import Michael.Ultra.GroundSingleUltrafilter

/-!
# Splitting a uniformly finite selector into single-valued relations

Choose one injection of each fiber into the common finite ordinal.
Its inverse fibers give an internal finite family of partial selectors.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω S F C i e t : M}

def groundPickFiber (S e D : M) : Prop :=
  ∀ t, belongs t D ↔ graphAt S e t

def groundPickFiberF (S e D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (graphAtF S.castSucc e.castSucc (Fin.last n)))

theorem realize_groundPickFiber (S e D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPickFiberF S e D).Realize a v ↔ groundPickFiber (v S) (v e) (v D) := by
  simp only [groundPickFiberF,groundPickFiber,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundFinitePick (Ω w S : M) : Prop :=
  ∃ p, belongs p w ∧ ∀ e, belongs e Ω → ∃ D, groundPickFiber S e D ∧ embeds D p

def groundFinitePickF (Ω w S : Fin n) : Code n :=
  let p := Fin.last n
  let e := Fin.last (n+1)
  let D := Fin.last (n+2)
  exQ (belongsF p w.castSucc ⊓ allQ (impQ (belongsF e Ω.castSucc.castSucc)
    (exQ (groundPickFiberF S.castSucc.castSucc.castSucc e.castSucc D ⊓
      embedsF D p.castSucc.castSucc))))

theorem realize_groundFinitePick (Ω w S : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFinitePickF Ω w S).Realize a v ↔ groundFinitePick (v Ω) (v w) (v S) := by
  simp only [groundFinitePickF,groundFinitePick,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_groundPickFiber,realize_embeds,Fin.snoc_last,Fin.snoc_castSucc]

def groundSelectorSlot (S F i C : M) : Prop :=
  ∀ z, belongs z C ↔ belongs z S ∧
    ∃ e t f, pairCode z e t ∧ graphAt F e f ∧ graphAt f t i

def groundSelectorSlotF (S F i C : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let z := Fin.last n
  let e := (Fin.last (n+1)).castSucc.castSucc
  let t := (Fin.last (n+2)).castSucc
  let f := Fin.last (n+3)
  allQ (iffQ (belongsF z C.castSucc) (belongsF z S.castSucc ⊓
    exQ (exQ (exQ (pairCodeF z.castSucc.castSucc.castSucc e t ⊓
      (graphAtF (l F) e f ⊓ graphAtF f t (l i)))))))

theorem realize_groundSelectorSlot (S F i C : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSelectorSlotF S F i C).Realize a v ↔
      groundSelectorSlot (v S) (v F) (v i) (v C) := by
  simp only [groundSelectorSlotF,groundSelectorSlot,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_pairCode,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_selector_slot (S F i : M) : ∃! C, groundSelectorSlot S F i C := by
  obtain ⟨C,hC⟩ := ground_separate S (exQ (exQ (exQ
    (pairCodeF 2 3 4 ⊓ (graphAtF 0 3 5 ⊓ graphAtF 5 4 1))))) ![F,i]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_pairCode,realize_graphAt] at hC
  have h : groundSelectorSlot S F i C := hC
  exact ⟨C,h,fun _ h' => extensionality fun z => (h' z).trans (h z).symm⟩

theorem groundSelectorSlot.at_iff (h : groundSelectorSlot S F i C) (e t : M) :
    graphAt C e t ↔ graphAt S e t ∧ ∃ f, graphAt F e f ∧ graphAt f t i := by
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨hs,_,_,f,hp',hef,hft⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact ⟨⟨z,hs,hp⟩,f,hef,hft⟩
  · rintro ⟨⟨z,hz,hp⟩,f,hf,ht⟩
    exact ⟨z,(h z).mpr ⟨hz,e,t,f,hp,hf,ht⟩,hp⟩

theorem groundFinitePick.split (h : groundFinitePick Ω w S) :
    ∃ X, groundFinite X w ∧ (∀ C, belongs C X → groundSinglePick C) ∧
      ∀ e, belongs e Ω → ∀ t, graphAt S e t → ∃ C, belongs C X ∧ graphAt C e t := by
  obtain ⟨p,hp,hs⟩ := h
  let φ : Code 4 := exQ (groundPickFiberF 0 2 4 ⊓ injectiveGraphF 3 4 1)
  have hv (e f : M) : φ.Realize default (Fin.snoc (Fin.snoc ![S,p] e) f) ↔
      ∃ D, groundPickFiber S e D ∧ injectiveGraph f D p := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundPickFiber,realize_injectiveGraph]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize Ω φ ![S,p] (by
    intro e he
    simp only [hv]
    obtain ⟨D,hD,f,hf⟩ := hs e he
    exact ⟨f,D,hD,hf⟩)
  simp only [hv] at he
  obtain ⟨X,G,hG,hg⟩ := ground_function p (groundSelectorSlotF 0 1 2 3) ![S,F] (by
    intro i _
    simp only [realize_groundSelectorSlot]
    exact ground_selector_slot S F i)
  have slot (i C : M) (hi : belongs i p) (hc : graphAt G i C) :
      groundSelectorSlot S F i C := (realize_groundSelectorSlot _ _ _ _ _ _).mp
        ((hg i hi C).mp hc)
  refine ⟨X,(groundFinite.omega_member hp).image hG,?_,?_⟩
  · intro C hC e t u ht hu
    obtain ⟨i,hi,hic⟩ := hG.2 C hC
    obtain ⟨_,f,hf,hft⟩ := ((slot i C hi hic).at_iff e t).mp ht
    obtain ⟨_,f',hf',hfu⟩ := ((slot i C hi hic).at_iff e u).mp hu
    obtain rfl := hF.single hf hf'
    obtain ⟨_,_,hfi⟩ := he e f hf
    exact hfi.2 _ _ _ ⟨hft,hfu⟩
  · intro e heΩ t het
    obtain ⟨f,hf,_⟩ := hF.entry heΩ
    obtain ⟨D,hD,hfi⟩ := he e f hf
    obtain ⟨i,hi,hti,_⟩ := hfi.1.2 t ((hD t).mpr het)
    obtain ⟨C,hC,hic,_⟩ := hG.1.2 i hi
    exact ⟨C,hC,((slot i C hi hic).at_iff e t).mpr ⟨het,f,hf,hti⟩⟩

end Michael.Internal
