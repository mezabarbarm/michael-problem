module

public import Michael.Forcing.GroundProjectedNameFamilies

/-! # First-order specifications of localized families and their projections -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLocalizedNameFamily (P R t X β Y N A : M) : Prop :=
  functionOn A Y ∧ ∀ i V, graphAt A i V → groundAtBits P β V ∧
    ∃ x, graphAt N i x ∧ groundNamedBits P R t X x V

def groundLocalizedNameFamilyF (P R t X β Y N A : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let V := (Fin.last (n+1)).castSucc
  let x := Fin.last (n+2)
  functionOnF A Y ⊓ allQ (allQ (impQ
    (graphAtF A.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundAtBitsF P.castSucc.castSucc β.castSucc.castSucc (Fin.last (n+1)) ⊓
      exQ (graphAtF (l N) i x ⊓ groundNamedBitsF (l P) (l R) (l t) (l X) x V))))

theorem realize_groundLocalizedNameFamily (P R t X β Y N A : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundLocalizedNameFamilyF P R t X β Y N A).Realize e v ↔
      groundLocalizedNameFamily (v P) (v R) (v t) (v X) (v β) (v Y) (v N) (v A) := by
  simp only [groundLocalizedNameFamilyF,groundLocalizedNameFamily,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_functionOn,realize_graphAt,realize_groundAtBits,
    realize_groundNamedBits,Fin.snoc_last,Fin.snoc_castSucc]

def groundNameFamilyTransfer (P R t Q S b F X Y N Z : M) : Prop :=
  functionOn Z Y ∧ ∀ i z, graphAt Z i z → ∃ x V W,
    graphAt N i x ∧ groundNamedBits P R t X x V ∧ groundBits Q S X W ∧
      groundBitTransport F V W ∧ groundBitName Q b X W z

def groundNameFamilyTransferF (P R t Q S b F X Y N Z : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let z := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc.castSucc
  let V := (Fin.last (n+3)).castSucc
  let W := Fin.last (n+4)
  functionOnF Z Y ⊓ allQ (allQ (impQ
    (graphAtF Z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (exQ (exQ (exQ (graphAtF (l N) i x ⊓
      (groundNamedBitsF (l P) (l R) (l t) (l X) x V ⊓
      (groundBitsF (l Q) (l S) (l X) W ⊓
      (groundBitTransportF (l F) V W ⊓ groundBitNameF (l Q) (l b) (l X) W z)))))))))

theorem realize_groundNameFamilyTransfer (P R t Q S b F X Y N Z : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundNameFamilyTransferF P R t Q S b F X Y N Z).Realize e v ↔
      groundNameFamilyTransfer (v P) (v R) (v t) (v Q) (v S) (v b) (v F)
        (v X) (v Y) (v N) (v Z) := by
  simp only [groundNameFamilyTransferF,groundNameFamilyTransfer,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_functionOn,realize_graphAt,realize_groundNamedBits,
    realize_groundBits,realize_groundBitTransport,realize_groundBitName,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t Q S b F X Y N Z A β γ T C w W K κ I : M}

theorem groundIndexSystem.localized_name_family (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (hX : embeds X K) (hY : embeds Y K)
    (hN : functionOn N Y) :
    ∃ A β, belongs β κ ∧ groundLocalizedNameFamily P R t X β Y N A := by
  obtain ⟨A,β,hA,hβ,he⟩ := h.named_bits_localize ht hh hr ho hc hX hY hN
  exact ⟨A,β,hβ,hA,he⟩

theorem groundLocalizedNameFamily.mono (h : groundLocalizedNameFamily P R t X β Y N A)
    (hβγ : isSubset β γ) : groundLocalizedNameFamily P R t X γ Y N A := by
  exact ⟨h.1,fun i V hi => ⟨(h.2 i V hi).1.mono hβγ,(h.2 i V hi).2⟩⟩

theorem groundLocalizedNameFamily.project (h : groundLocalizedNameFamily P R t X β Y N A)
    (ho : preorderOn P R) (hf : groundPrefixStage P R T C w β Q S b F) :
    ∃ Z, groundNameFamilyTransfer P R t Q S b F X Y N Z := by
  obtain ⟨Z,hZ,hZe⟩ := hf.named_bit_family ho h.1 (by
    intro i V hi
    obtain ⟨hat,x,hx,hv⟩ := h.2 i V hi
    exact ⟨hv.1,hat⟩)
  refine ⟨Z,hZ,?_⟩
  intro i z hz
  obtain ⟨V,W,hV,hW,hVW,hz⟩ := hZe i z hz
  obtain ⟨_,x,hx,hv⟩ := h.2 i V hV
  exact ⟨x,V,W,hx,hv,hW,hVW,hz⟩

theorem groundNameFamilyTransfer.name
    (h : groundNameFamilyTransfer P R t Q S b F X Y N Z)
    {i z : M} (hiz : graphAt Z i z) : groundName Q z := by
  obtain ⟨_,_,_,_,_,_,_,hz⟩ := h.2 i z hiz
  exact hz.1

theorem groundNameFamilyTransfer.trace
    (h : groundNameFamilyTransfer P R t Q S b F X Y N Z)
    (hN : functionOn N Y) (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b)
    {i : M} {x : GroundName P} {z : GroundName Q}
    (hx : graphAt N i x.val) (hz : graphAt Z i z.val)
    {G : Set M} (hg : GroundGeneric P R G)
    (hsub : isSubset (hg.interpret ho.preorder x) (hg.embed ho X)) :
    GroundSetTrace hg ho (hg.project ho.preorder hf) hs X
      (hg.interpret ho.preorder x) ((hg.project ho.preorder hf).interpret hs.preorder z) := by
  obtain ⟨x',V,W,hx',hv,hW,hVW,hz'⟩ := h.2 i z.val hz
  have ex : x' = x.val := hN.single hx' hx
  subst x'
  exact hv.projected_trace hz' hW hVW hf ho hs hg hsub

end Michael.Internal
