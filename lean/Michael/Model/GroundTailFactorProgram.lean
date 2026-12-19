module

public import Michael.Model.GroundTailFactorSchedule
public import Michael.Model.GroundSumLocalProgram
public import Michael.Forcing.GroundRelativeLaverPredensityCompose

/-!
# One-step instructions for fusion in the real quotient

A legal state may contain arbitrary extra data, such as a finite family
of readings. The two mandatory observables are the cut and one full
active condition. Only a single next move has to be found from each
legal state; the relation comparing the observables and its internal
orbit are built here. Neither an external countable choice nor a
generic filter directed over countable sets is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Q Z γ δ w X N C A n m g x y i k r s : M}

/-- Comparison of observations: a later cut, a separatively stronger
condition, and literally unchanged letters on the frozen interval. -/
def groundTailMove (Z γ i r k s : M) : Prop :=
  belongs i k ∧ (∀ z, graphAt Z z s → groundCompatible Z z r) ∧
  ∀ j a, belongs j i → ¬belongs j γ → graphAt r j a → graphAt s j a

def groundTailMoveF {a : ℕ} (Z γ i r k s : Fin a) : Code a := groundReindex
  (belongsF 2 4 ⊓ (allQ (impQ (graphAtF 0 6 5) (groundCompatibleF 0 6 3)) ⊓
    allQ (allQ (impQ (belongsF 6 2) (impQ (notQ (belongsF 6 1))
      (impQ (graphAtF 3 6 7) (graphAtF 5 6 7))))))) ![Z,γ,i,r,k,s]

omit [M ⊨ ZFC.theory] in
theorem realize_groundTailMove {a : ℕ} (Z γ i r k s : Fin a) (e : Empty → M) (v : Fin a → M) :
    (groundTailMoveF Z γ i r k s).Realize e v ↔
      groundTailMove (v Z) (v γ) (v i) (v r) (v k) (v s) := by
  simp only [groundTailMoveF,groundTailMove,realize_groundReindex,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_belongs,realize_groundCompatible,realize_graphAt]
  rfl

omit [M ⊨ ZFC.theory] in
theorem groundTailMove.trans {l t : M} (h : groundTailMove Z γ i r k s)
    (h' : groundTailMove Z γ k s l t) (hz : preorderOn Q Z) (hl : ordinalSet l) :
    groundTailMove Z γ i r l t := by
  refine ⟨hl.1 _ h'.1 _ h.1,?_,fun j a hj hn ha =>
    h'.2.2 j a ((hl.member h'.1).1 _ h.1 _ hj) hn (h.2.2 j a hj hn ha)⟩
  intro z hz'
  obtain ⟨u,huz,hus⟩ := h'.2.1 z hz'
  obtain ⟨v,hvu,hvr⟩ := h.2.1 u hus
  exact ⟨v,hz.2.2 _ _ _ hvu huz,hvr⟩

/-- N is the internal relation of legal states. The next-state witness
may be proved by any means; no choice rule is assumed. -/
structure GroundTailProgram (Q Z w γ δ X N C A : M) : Prop where
  cuts : functionGraph C X δ
  conditions : functionGraph A X Q
  base : ∀ n x i, belongs n w → belongs x X → graphAt N n x → graphAt C x i → isSubset γ i
  cofinal : ∀ d, belongs d δ → ∃ n, belongs n w ∧
    ∀ x i, belongs x X → graphAt N n x → graphAt C x i → belongs d i
  start : ∃ e x, isEmptySet e ∧ belongs x X ∧ graphAt N e x
  step : ∀ n, belongs n w → ∀ x i r, belongs x X → graphAt N n x →
    graphAt C x i → graphAt A x r → ∀ m, isSuccessor n m →
      ∃ y k s, belongs y X ∧ graphAt N m y ∧ graphAt C y k ∧ graphAt A y s ∧
        groundTailMove Z γ i r k s

variable (h : GroundTailProgram Q Z w γ δ X N C A)

include h in
/-- Internal dependent choice followed by internal induction:
comparisons between arbitrary times in the model follow from
comparisons at immediate successor times. -/
theorem GroundTailProgram.orbit (hw : omegaSet w) (hd : ordinalSet δ) (hz : preorderOn Q Z) :
    ∃ g, functionGraph g w X ∧ (∀ n x, graphAt g n x → graphAt N n x) ∧
      ∀ n m x y i r k s, belongs n m → graphAt g n x → graphAt g m y →
        graphAt C x i → graphAt A x r → graphAt C y k → graphAt A y s →
        groundTailMove Z γ i r k s := by
  obtain ⟨E,hE⟩ := groundLocalRequest.relation X X
    (exQ (exQ (exQ (exQ (graphAtF 2 4 6 ⊓ (graphAtF 3 4 7 ⊓
      (graphAtF 2 5 8 ⊓ (graphAtF 3 5 9 ⊓ groundTailMoveF 0 1 6 7 8 9)))))))) ![Z,γ,C,A]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundTailMove] at hE
  change ∀ x y, graphAt E x y ↔ belongs x X ∧ belongs y X ∧
    ∃ i r k s, graphAt C x i ∧ graphAt A x r ∧ graphAt C y k ∧ graphAt A y s ∧
      groundTailMove Z γ i r k s at hE
  have hc : functionOn C X := ⟨δ,h.cuts⟩
  have ha : functionOn A X := ⟨Q,h.conditions⟩
  have serial : groundSerialClock w X N E := by
    refine ⟨h.start,?_⟩
    intro n hn x hx hn' m hnm
    obtain ⟨i,hi,_⟩ := hc.entry hx
    obtain ⟨r,hr,_⟩ := ha.entry hx
    obtain ⟨y,k,s,hy,hm,hk,hs,hmove⟩ := h.step n hn x i r hx hn' hi hr m hnm
    exact ⟨y,hy,(hE _ _).mpr ⟨hx,hy,i,r,k,s,hi,hr,hk,hs,hmove⟩,hm⟩
  obtain ⟨g,hg,live,next⟩ := serial.run hw
  have gon : functionOn g w := ⟨X,hg⟩
  refine ⟨g,hg,live,?_⟩
  intro n m x y i r k s hnm hx hy hi hr hk hs
  have ind := ground_omega_induction hw
    (impQ (belongsF 0 4) (allQ (impQ (graphAtF 1 4 5) (graphAtF 2 3 5)))) ![n,g,E,x]
  simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,
    realize_belongs] at ind
  have hxy : graphAt E x y := by
    apply ind _ _ m (gon.domain hy) hnm y hy
    · intro e he hne
      exact (he n hne).elim
    · intro t ht ih l htl hnl v hv
      obtain ⟨u,hu,_⟩ := gon.entry ht
      have e := next t l u v htl hu hv
      rcases (htl n).mp hnl with hnt|rfl
      · obtain ⟨hx',_,i',r',a,b,hi',hr',ha',hb,h1⟩ := (hE x u).mp (ih hnt u hu)
        obtain ⟨_,hv',a',b',d,q,ha'',hb',hd',hq,h2⟩ := (hE u v).mp e
        obtain rfl := hc.single ha' ha''
        obtain rfl := ha.single hb hb'
        exact (hE x v).mpr ⟨hx',hv',i',r',d,q,hi',hr',hd',hq,
          h1.trans h2 hz (hd.member (h.cuts.value hv' hd'))⟩
      · obtain rfl := gon.single hx hu
        exact e
  obtain ⟨_,_,_,_,_,_,hi',hr',hk',hs',hm⟩ := (hE x y).mp hxy
  obtain rfl := hc.single hi hi'
  obtain rfl := hc.single hk hk'
  obtain rfl := ha.single hr hr'
  obtain rfl := ha.single hs hs'
  exact hm

end Michael.Internal
