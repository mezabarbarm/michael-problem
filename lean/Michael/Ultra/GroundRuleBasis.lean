module

public import Michael.Ultra.GroundSelectorFamily

/-!
# Filter basis from the invariant on finite subfamilies

The sets in the basis require a common cutoff, one delay, one
domination target and all tests from a finite family of rules.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω A R R' N N' q q' g g' D D' : M}

def groundUltraTarget (Ω w R N q g D : M) : Prop :=
  ∀ e, belongs e D ↔ belongs e Ω ∧ groundUltraRequest N g e ∧
    ∀ r, belongs r R → groundUltraAccept w r q N e

def groundUltraTargetBody (_Ω w R N q g e : Fin n) : Code n :=
  groundUltraRequestF N g e ⊓
    allQ (impQ (belongsF (Fin.last n) R.castSucc)
      (groundUltraAcceptF w.castSucc (Fin.last n) q.castSucc N.castSucc e.castSucc))

def groundUltraTargetF (Ω w R N q g D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc) (belongsF (Fin.last n) Ω.castSucc ⊓
    groundUltraTargetBody Ω.castSucc w.castSucc R.castSucc N.castSucc q.castSucc g.castSucc
      (Fin.last n)))

theorem realize_groundUltraTarget (Ω w R N q g D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraTargetF Ω w R N q g D).Realize a v ↔
      groundUltraTarget (v Ω) (v w) (v R) (v N) (v q) (v g) (v D) := by
  simp only [groundUltraTargetF,groundUltraTargetBody,groundUltraTarget,allQ,iffQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_groundUltraRequest,realize_groundUltraAccept,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRuleBasis (Ω w A B : M) : Prop :=
  ∀ D, belongs D B ↔ ∃ R N q g, isSubset R A ∧ groundFinite R w ∧ belongs N w ∧
    groundMonPlus w q ∧ groundMonPlus w g ∧ groundUltraTarget Ω w R N q g D

variable [M ⊨ ZFC.theory]

theorem ground_ultra_target (Ω w R N q g : M) : ∃! D, groundUltraTarget Ω w R N q g D := by
  obtain ⟨D,hd⟩ := ground_separate Ω (groundUltraTargetBody 0 1 2 3 4 5 6) ![Ω,w,R,N,q,g]
  simp only [groundUltraTargetBody,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_groundUltraRequest,realize_groundUltraAccept] at hd
  have h : groundUltraTarget Ω w R N q g D := hd
  exact ⟨D,h,fun _ h' => extensionality fun e => (h' e).trans (h e).symm⟩

theorem ground_rule_basis (Ω w A : M) : ∃ B, groundRuleBasis Ω w A B := by
  obtain ⟨W,hW⟩ := ground_powerset Ω
  let φ : Code 4 := exQ (exQ (exQ (exQ (isSubsetF 4 2 ⊓ (groundFiniteF 4 1 ⊓
    (belongsF 5 1 ⊓ (groundMonPlusF 1 6 ⊓ (groundMonPlusF 1 7 ⊓
      groundUltraTargetF 0 1 4 5 6 7 3))))))))
  obtain ⟨B,hB⟩ := ground_separate W φ ![Ω,w,A]
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_isSubset,
    realize_groundFinite,realize_belongs,realize_groundMonPlus,realize_groundUltraTarget] at hB
  refine ⟨B,fun D => (hB D).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := h
  exact (hW D).mpr fun e he => ((hd e).mp he).1

theorem groundUltraTarget.anti (h : groundUltraTarget Ω w R N q g D)
    (h' : groundUltraTarget Ω w R' N' q' g' D') (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hR : isSubset R R') (hn : belongs N w) (hN : isSubset N N')
    (hq : groundMonPlus w q) (hq' : groundMonPlus w q') (hqq : groundUltraAbove q' q)
    (hg' : groundMonPlus w g') (hgg : groundUltraAbove g' g) : isSubset D' D := by
  intro e he
  obtain ⟨he,⟨m,C,hp,hn',t,ht,hdom⟩,hr⟩ := (h' e).mp he
  have hrow := hΩ.row he hp
  have hnm := (hw.member_ordinal hn).subset_mem
    (hw.member_ordinal (hw.transitive m hrow.1 N' hn')) (hw.member_ordinal hrow.1) hN hn'
  refine (h e).mpr ⟨he,⟨m,C,hp,hnm,t,ht,?_⟩,
    fun r h => (hr r (hR r h)).weaken hw hΩ he hq' hq hqq hN⟩
  intro k a b hka hkb
  have hk := hw.transitive m hrow.1 k
    ((show functionOn t m from ⟨w,(hrow.2.2.2.2 t ht).1⟩).domain hkb)
  obtain ⟨c,_,hkc,_⟩ := hg'.1.2 k hk
  exact fun z hz => hdom k c b hkc hkb z (hgg k a c hka hkc z hz)

theorem groundRuleBasis.basis {B : M} (h : groundRuleBasis Ω w A B) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (hi : groundUltraInvariant Ω w A) : groundFilterBasis Ω B := by
  refine ⟨?_,fun D hd e he => ?_,?_,?_⟩
  · obtain ⟨o,ho,he⟩ := hw.1.1
    obtain ⟨g,hg⟩ := hw.monPlus
    obtain ⟨D,hd,_⟩ := ground_ultra_target Ω w o o g g
    exact ⟨D,(h D).mpr ⟨o,o,g,g,fun x hx => (he x hx).elim,.empty hw he,ho,hg,hg,hd⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,ht⟩ := (h D).mp hd
    exact ((ht e).mp he).1
  · intro D hd
    obtain ⟨R,N,q,g,hR,hf,hn,hq,hg,ht⟩ := (h D).mp hd
    obtain ⟨b,_,hu⟩ := hi R hR hf
    obtain ⟨G,hG⟩ := doubleton_exists g g
    have hs := singleton_iff.mpr hG
    have hgg := (hs g).mpr rfl
    obtain ⟨e,he,m,C,hp,hNm,_,hr,hgt,_⟩ := hu R N N q G
      ⟨hf,fun _ => id,hn,hn,hq,.singleton hw hs,fun hem => hem g hgg,
        fun x hx => ((hs x).mp hx).symm ▸ hg⟩
    obtain ⟨t,ht',hab⟩ := hgt g hgg
    exact ⟨e,(ht e).mpr ⟨he,⟨m,C,hp,hNm,t,ht',hab.1⟩,hr⟩⟩
  · intro D E hd he
    obtain ⟨R,N,q,g,hR,hf,hn,hq,hg,ht⟩ := (h D).mp hd
    obtain ⟨S,K,u,x,hS,hf',hk,hu,hx,ht'⟩ := (h E).mp he
    obtain ⟨T,hT⟩ := ground_union₂ R S
    obtain ⟨j,hj,hnj,hkj⟩ := hw.bound_step hn hk
    obtain ⟨v,hv,hvq,hvu⟩ := ground_pair_envelope hw hq.1 hu.1
    obtain ⟨y,hy,hyg,hyx⟩ := ground_pair_envelope hw hg.1 hx.1
    obtain ⟨V,hV,_⟩ := ground_ultra_target Ω w T j v y
    exact ⟨V,(h V).mpr ⟨T,j,v,y,fun r hr => ((hT r).mp hr).elim (hR r) (hS r),
      hf.union hw hf' (fun _ => (hT _).mp),hj,hv,hy,hV⟩,
      ht.anti hV hw hΩ (fun _ h => (hT _).mpr (.inl h)) hn hnj hq hv hvq hy hyg,
      ht'.anti hV hw hΩ (fun _ h => (hT _).mpr (.inr h)) hk
        ((hw.member_ordinal hj).1 K hkj) hu hv hvu hy hyx⟩

end Michael.Internal
