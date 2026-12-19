module

public import Michael.Ultra.GroundRuleBasis

/-!
# One internal ultrafilter for domination and all single-valued selectors

The thinning requirement is separate. The test for a graph depends
only on its intersection with the entry by finite-word product.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω L A B U T X W K : M}

def groundRulesHeld (w A U : M) : Prop :=
  ∀ r, belongs r A → ∀ q, groundMonPlus w q → ∀ N, belongs N w →
    ∃ D, belongs D U ∧ ∀ e, belongs e D → groundUltraAccept w r q N e

def groundSingleSelectors (Ω w U : M) : Prop :=
  ultrafilterOn Ω U ∧ ∀ S, groundSinglePick S → ∃ f, groundMonPlus w f ∧
    ∀ q, functionGraph q w w → ∀ N, belongs N w →
      ∃ D, belongs D U ∧ ∀ e, belongs e D → groundSelectorTest S f q N e

def groundSingleSelectorsF (Ω w U : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let S := Fin.last n
  let f := Fin.last (n+1)
  let q := Fin.last (n+2)
  let N := Fin.last (n+3)
  let D := Fin.last (n+4)
  let e := Fin.last (n+5)
  let test := allQ (impQ (belongsF e D.castSucc)
    (groundSelectorTestF S.castSucc.castSucc.castSucc.castSucc.castSucc
      f.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc N.castSucc.castSucc e))
  let holds := allQ (impQ (belongsF N (l w).castSucc.castSucc)
    (exQ (belongsF D (l U).castSucc.castSucc.castSucc ⊓ test)))
  groundUltraF Ω U ⊓ allQ (impQ (groundSinglePickF S) (exQ (groundMonPlusF (l w) f ⊓
    allQ (impQ (functionGraphF q (l w).castSucc (l w).castSucc) holds))))

variable [M ⊨ ZFC.theory]

theorem realize_groundSingleSelectors (Ω w U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSingleSelectorsF Ω w U).Realize a v ↔ groundSingleSelectors (v Ω) (v w) (v U) := by
  simp only [groundSingleSelectorsF,groundSingleSelectors,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_groundUltra,realize_groundSinglePick,realize_groundMonPlus,realize_functionGraph,
    realize_belongs,realize_groundSelectorTest,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundRuleBasis.domination (h : groundRuleBasis Ω w A B) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (hu : ultrafilterOn Ω U) (hs : isSubset B U) :
    groundUltraDomination Ω w U := by
  intro N hn g hg
  obtain ⟨f,hf,hfg⟩ := ground_monotone_envelope hw hg
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨D,hd,_⟩ := ground_ultra_target Ω w o N f f
  have hD := hs D ((h D).mpr ⟨o,N,f,f,fun x hx => (ho x hx).elim,.empty hw ho,hn,hf,hf,hd⟩)
  obtain ⟨E,he,_⟩ := ground_ultra_basic Ω N g
  refine ⟨E,hu.upward D E hD ?_ (fun x hx => ((he x).mp hx).1),he⟩
  intro e hed
  obtain ⟨heΩ,⟨m,C,hp,hNm,t,ht,htf⟩,_⟩ := (hd e).mp hed
  have hrow := hΩ.row heΩ hp
  refine (he e).mpr ⟨heΩ,m,C,hp,hNm,t,ht,?_⟩
  intro k a b hka hkb
  obtain ⟨c,_,hkc,_⟩ := hf.1.2 k ((show functionOn g w from ⟨w,hg⟩).domain hka)
  exact fun z hz => htf k c b hkc hkb z (hfg k a c hka hkc z hz)

theorem groundRuleBasis.held (h : groundRuleBasis Ω w A B) (hw : omegaSet w)
    (hs : isSubset B U) : groundRulesHeld w A U := by
  intro r hr q hq N hn
  obtain ⟨R,hR⟩ := doubleton_exists r r
  have hR' := singleton_iff.mpr hR
  obtain ⟨D,hd,_⟩ := ground_ultra_target Ω w R N q q
  have hD := hs D ((h D).mpr ⟨R,N,q,q,
    fun x hx => ((hR' x).mp hx).symm ▸ hr,.singleton hw hR',hn,hq,hq,hd⟩)
  exact ⟨D,hD,fun e he => ((hd e).mp he).2.2 r ((hR' r).mpr rfl)⟩

theorem groundUltraInvariant.ultrafilter (hi : groundUltraInvariant Ω w A) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (hl : groundUltraLengths w Ω L) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraDomination Ω w U ∧ groundRulesHeld w A U := by
  obtain ⟨B,hB⟩ := ground_rule_basis Ω w A
  obtain ⟨U,hu,hs⟩ := (hB.basis hw hΩ hi).extend
  have hd := hB.domination hw hΩ hu hs
  have hlong := hd.long hu hl
  exact ⟨U,hlong.free hu hl.1,hlong,hd,hB.held hw hs⟩

theorem groundRulesHeld.selectors (h : groundRulesHeld w A U)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hu : ultrafilterOn Ω U)
    (ht : groundSequences T w w) (hX : groundProduct X Ω T)
    (hs : ∀ S, isSubset S X → groundSinglePick S →
      ∃ f r, groundMonPlus w f ∧ pairCode r S f ∧ belongs r A) :
    groundSingleSelectors Ω w U := by
  refine ⟨hu,fun S hS => ?_⟩
  obtain ⟨S',hS',_⟩ := ground_regular_inf S X
  have hsub : isSubset S' S := fun y hy => ((hS' y).mp hy).1
  obtain ⟨f,r,hf,hr,hra⟩ := hs S' (fun y hy => ((hS' y).mp hy).2)
    (fun e t u he he' => hS e t u (he.mono hsub) (he'.mono hsub))
  refine ⟨f,hf,fun q hq N hn => ?_⟩
  obtain ⟨q',hq',hle⟩ := ground_monotone_envelope hw hq
  obtain ⟨D,hD,hd⟩ := h r hra q' hq' N hn
  refine ⟨D,hD,fun e he m C hp t htC hst => ?_⟩
  have heΩ := hu.typed D hD e he
  have hrow := hΩ.row heΩ hp
  have htf := (hrow.2.2.2.2 t htC).1
  have hst' : graphAt S' e t := by
    obtain ⟨z,hz,hpair⟩ := hst
    exact ⟨z,(hS' z).mpr ⟨hz,(hX z).mpr ⟨e,heΩ,t,(ht t).mpr ⟨m,hrow.1,htf⟩,hpair⟩⟩,hpair⟩
  have hwin := (hd e he S' f hr).2 hf m C hp t htC hst'
  refine hwin.mono hw hrow.1 htf hf.1 hq hq' hle (fun _ => id) ?_
  intro i hi _ a b hia hib
  obtain rfl := hf.1.single hi hia hib
  exact fun _ => id

theorem ground_single_ultrafilter (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hl : groundUltraLengths w Ω L) (hK : groundHartogs w K) (hW : powerSet W w)
    (hk : embeds W K) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraDomination Ω w U ∧
      groundSingleSelectors Ω w U := by
  obtain ⟨T,X,A,ht,hX,hi,hs⟩ := ground_selector_family hw hΩ hK hW hk
  obtain ⟨U,hu,hL,hd,h⟩ := hi.ultrafilter hw hΩ hl
  exact ⟨U,hu,hL,hd,h.selectors hw hΩ hu.1 ht hX hs⟩

end Michael.Internal
