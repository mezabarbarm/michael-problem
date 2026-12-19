module

public import Michael.Ultra.GroundSlowSelectorDiagonal
public import Michael.Forcing.GroundUniformize

/-! # Internal choice of all good successor sets at once -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω w U T T' S C L : M} {d : ℕ}

def groundSlowTestF (l m r t a q : Fin d) : Code d :=
  let z (i : Fin d) := i.castSucc.castSucc
  let n := (Fin.last d).castSucc
  let j := Fin.last (d+1)
  let v (i : Fin (d+2)) := i.castSucc.castSucc.castSucc
  let k := (Fin.last (d+2)).castSucc.castSucc
  let b := (Fin.last (d+3)).castSucc
  let c := Fin.last (d+4)
  exQ <| exQ <| isSubsetF (z l) n ⊓ belongsF n (z m) ⊓ graphAtF (z q) n j ⊓ belongsF j (z m) ⊓
    (allQ <| allQ <| allQ <| impQ (isSubsetF (v n) k) <| impQ (isSubsetF k (v j)) <|
      impQ (graphAtF (v (z t)) k b) <| impQ (graphAtF (v (z a)) k c) <|
        isSubsetF b c ⊓ isSubsetF (v (z r)) c)

theorem realize_groundSlowTest (l m r t a q : Fin d) (e : Empty → M) (u : Fin d → M) :
    (groundSlowTestF l m r t a q).Realize e u ↔ groundSlowTest (u l) (u m) (u r) (u t) (u a) (u q) := by
  simp only [groundSlowTestF,groundSlowTest,exQ,allQ,impQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_isSubset,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨n,j,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
    exact ⟨n,j,h1,h2,h3,h4,h5⟩
  · rintro ⟨n,j,h1,h2,h3,h4,h5⟩
    exact ⟨n,j,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩

def groundSlowNodeChoice (S C L U a q s A : M) : Prop :=
  belongs A U ∧ ∀ B r l, graphAt S s B → graphAt C s r → graphAt L s l →
    ∀ e m D t, belongs e A → pairCode e m D → belongs t D → graphAt B e t →
      groundSlowTest l m r t a q

def groundSlowNodeChoiceF (S C L U a q s A : Fin d) : Code d :=
  let z (i : Fin d) := i.castSucc.castSucc.castSucc
  let B := (Fin.last d).castSucc.castSucc
  let r := (Fin.last (d+1)).castSucc
  let l := Fin.last (d+2)
  let v (i : Fin (d+3)) := i.castSucc.castSucc.castSucc.castSucc
  let e := (Fin.last (d+3)).castSucc.castSucc.castSucc
  let m := (Fin.last (d+4)).castSucc.castSucc
  let D := (Fin.last (d+5)).castSucc
  let t := Fin.last (d+6)
  belongsF A U ⊓ (allQ <| allQ <| allQ <|
    impQ (graphAtF (z S) (z s) B) <| impQ (graphAtF (z C) (z s) r) <|
    impQ (graphAtF (z L) (z s) l) <| allQ <| allQ <| allQ <| allQ <|
    impQ (belongsF e (v (z A))) <| impQ (pairCodeF e m D) <| impQ (belongsF t D) <|
    impQ (graphAtF (v B) e t) (groundSlowTestF (v l) m (v r) t (v (z a)) (v (z q))))

theorem realize_groundSlowNodeChoice (S C L U a q s A : Fin d) (e : Empty → M) (u : Fin d → M) :
    (groundSlowNodeChoiceF S C L U a q s A).Realize e u ↔
      groundSlowNodeChoice (u S) (u C) (u L) (u U) (u a) (u q) (u s) (u A) := by
  simp only [groundSlowNodeChoiceF,groundSlowNodeChoice,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    realize_pairCode,realize_groundSlowTest,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraSelectors.slow_successors (h : groundUltraSelectors Ω w U)
    (hu : ultrafilterOn Ω U) (hΩ : groundUltraEntries w Ω)
    (hw : omegaSet w) (hc : embeds T w) (hS : functionOn S T)
    (hSel : ∀ s B, graphAt S s B → groundFinitePick Ω w B)
    (hTT : isSubset T T') (hC : functionGraph C T' w) (hL : functionGraph L T' w) :
    ∃ a, groundMonPlus w a ∧ ∀ q, groundBairePlus w q →
      ∃ F, functionGraph F T U ∧ ∀ s A, graphAt F s A → groundSlowNodeChoice S C L U a q s A := by
  obtain ⟨a,ha,hd⟩ := h.slow_diagonal hu hΩ hw hc hS hSel hTT hC hL
  refine ⟨a,ha,?_⟩
  intro q hq
  let φ : Code 8 := groundSlowNodeChoiceF 0 1 2 3 4 5 6 7
  have hv (s A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![S,C,L,U,a,q] s) A) ↔
      groundSlowNodeChoice S C L U a q s A := by
    simp [φ,realize_groundSlowNodeChoice]
  obtain ⟨F,hF,hg⟩ := ground_uniformize T φ ![S,C,L,U,a,q] (by
    intro s hs
    obtain ⟨B,hB,hBu⟩ := hS.entry hs
    obtain ⟨r,_,hr,hru⟩ := hC.2 s (hTT s hs)
    obtain ⟨l,_,hl,hlu⟩ := hL.2 s (hTT s hs)
    obtain ⟨A,hA,hg⟩ := hd q hq s B r l hs hB hr hl
    exact ⟨A,(hv _ _).mpr ⟨hA,fun B' r' l' hB' hr' hl' => by
      obtain rfl := hBu _ hB'
      obtain rfl := hru _ hr'
      obtain rfl := hlu _ hl'
      exact hg⟩⟩)
  simp only [hv] at hg
  exact ⟨F,hF.bounded_by (fun s A h => (hg s A h).1),hg⟩

end Michael.Internal
