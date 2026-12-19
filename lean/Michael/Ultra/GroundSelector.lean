module

public import Michael.Ultra.GroundAdjoin

/-!
# Adjoining the window tests for one selector

The relation may be partial. Only uniqueness of the selected word at
each entry is used. The binary cell result uses the same crossing lemma.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w A b S D f q N r e k : M}

def groundSinglePick (S : M) : Prop :=
  ∀ e t u, graphAt S e t → graphAt S e u → t = u

def groundSinglePickF (S : Fin n) : Code n :=
  let e := (Fin.last n).castSucc.castSucc
  let t := (Fin.last (n+1)).castSucc
  let u := Fin.last (n+2)
  let s := S.castSucc.castSucc.castSucc
  allQ (allQ (allQ (impQ (graphAtF s e t) (impQ (graphAtF s e u) (sameF t u)))))

theorem realize_groundSinglePick (S : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSinglePickF S).Realize a v ↔ groundSinglePick (v S) := by
  simp only [groundSinglePickF,groundSinglePick,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_same,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundUltraAccept.selector (hw : omegaSet w) (hf : groundMonPlus w f)
    (hr : pairCode r S f) : groundUltraAccept w r q N e ↔ groundSelectorTest S f q N e := by
  refine ⟨fun h => (h S f hr).2 hf,fun h D g hp => ?_⟩
  obtain ⟨rfl,rfl⟩ := hr.inj hp
  exact ⟨fun he => (hf.nonempty hw he).elim,fun _ => h⟩

theorem groundUltraAccept.cell (hw : omegaSet w) (hk : isEmptySet k) (hr : pairCode r D k) :
    groundUltraAccept w r q N e ↔ belongs e D := by
  refine ⟨fun h => (h D k hr).1 hk,fun h S f hp => ?_⟩
  obtain ⟨rfl,rfl⟩ := hr.inj hp
  exact ⟨fun _ => h,fun hf => (hf.nonempty hw hk).elim⟩

theorem groundUltraUniform.selector (h : groundUltraUniform Ω w A b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (hs : groundSinglePick S) :
    ∃ f r, groundMonPlus w f ∧ groundEventuallyLE b f w ∧ pairCode r S f ∧
      groundUltraAdmits Ω w A r f := by
  have hn : ¬isEmptySet w := by
    obtain ⟨i,hi,_⟩ := hw.1.1
    exact fun he => he i hi
  have hp : groundRulePossible Ω w A b S w ∨ groundRulePossible Ω w A b S w := by
    apply h.adjoin hw hΩ hb
    intro f r g s hf hg hr hr' e q N q' N' _ hsep
    have hp := (hr.resolve_left (fun h => hn h.1)).2
    have hp' := (hr'.resolve_left (fun h => hn h.1)).2
    rw [groundUltraAccept.selector hw hf hp,groundUltraAccept.selector hw hg hp']
    by_cases htest : groundSelectorTest S f q N e
    · exact .inl htest
    unfold groundSelectorTest at htest
    push Not at htest
    obtain ⟨m,D,hp,t,ht,hst,hn⟩ := htest
    refine .inr (fun i B hi u _ hsu => ?_)
    obtain ⟨rfl,rfl⟩ := hp.inj hi
    obtain rfl := hs e t u hst hsu
    exact hsep m D hp t ht hn
  obtain ⟨f,r,hf,hbf,hr,ha⟩ := hp.elim id id
  exact ⟨f,r,hf,hbf,(hr.resolve_left (fun h => hn h.1)).2,ha⟩

theorem groundUltraUniform.partition (h : groundUltraUniform Ω w A b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (hk : isEmptySet k) (hc : ∀ e, belongs e Ω → belongs e S ∨ belongs e D) :
    groundRulePossible Ω w A b S k ∨ groundRulePossible Ω w A b D k := by
  apply h.adjoin hw hΩ hb
  intro f r g s _ _ hr hr' e q N q' N' he _
  have hp := (hr.resolve_right (fun h => h.1 hk)).2
  have hp' := (hr'.resolve_right (fun h => h.1 hk)).2
  rw [groundUltraAccept.cell hw hk hp,groundUltraAccept.cell hw hk hp']
  exact hc e he

end Michael.Internal
