module

public import Michael.Forcing.GroundBitTransport

/-!
# The final power set of omega is bounded by omega two

Each proper prefix supplies an internal family of at most K regular
graphs. Pull them back to the full order and take a uniform union over
the kappa many cuts. Localization of the range of any given graph
ensures agreement with a member of this union on a dense set.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q S F w V W A B K C T β b Y κ I L : M}

def groundAtBits (P β V : M) : Prop :=
  ∀ i A, graphAt V i A → ∀ p q a, belongs p P → belongs q P →
    groundRestriction a p β → groundRestriction a q β → belongs p A → belongs q A

def groundAtBitsF (P β V : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  let D := A.castSucc.castSucc.castSucc
  let p := (Fin.last (n+2)).castSucc.castSucc
  let q := (Fin.last (n+3)).castSucc
  let a := Fin.last (n+4)
  allQ (allQ (impQ (graphAtF V.castSucc.castSucc i A)
    (allQ (allQ (allQ (impQ (belongsF p (l P)) (impQ (belongsF q (l P))
      (impQ (groundRestrictionF a p (l β)) (impQ (groundRestrictionF a q (l β))
        (impQ (belongsF p D) (belongsF q D)))))))))))

theorem realize_groundAtBits (P β V : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundAtBitsF P β V).Realize e v ↔ groundAtBits (v P) (v β) (v V) := by
  simp only [groundAtBitsF,groundAtBits,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_belongs,realize_groundRestriction,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundStageBitCover (P R w β Y : M) : Prop :=
  ∀ V, groundBits P R w V → groundAtBits P β V → ∀ p, belongs p P → ∃ q, graphAt R q p ∧
    ∃ W, belongs W Y ∧ groundBits P R w W ∧ groundBitAgree R q V W

def groundStageBitCoverF (P R w β Y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let V := (Fin.last n).castSucc.castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc
  let q := Fin.last (n+2)
  let W := Fin.last (n+3)
  allQ (impQ (groundBitsF P.castSucc R.castSucc w.castSucc (Fin.last n))
    (impQ (groundAtBitsF P.castSucc β.castSucc (Fin.last n))
    (allQ (impQ (belongsF (Fin.last (n+1)) P.castSucc.castSucc)
      (exQ (graphAtF R.castSucc.castSucc.castSucc q p ⊓ exQ (belongsF W (l Y) ⊓
        (groundBitsF (l P) (l R) (l w) W ⊓ groundBitAgreeF (l R) q.castSucc V W))))))))

theorem realize_groundStageBitCover (P R w β Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundStageBitCoverF P R w β Y).Realize a v ↔
      groundStageBitCover (v P) (v R) (v w) (v β) (v Y) := by
  simp only [groundStageBitCoverF,groundStageBitCover,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_groundBits,realize_groundBitAgree,
    realize_groundAtBits,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundPrefixStage.stage_cover (hf : groundPrefixStage P R T C w β Q S b F)
    (ho : preorderOn P R) (hy : groundBitCover Q S w Y) (hY : embeds Y K) :
    ∃ Z, groundStageBitCover P R w β Z ∧ embeds Z K := by
  obtain ⟨D,hD⟩ := ground_separate Y (groundBitsF 0 1 2 3) ![Q,S,w]
  have hd (W : M) : belongs W D ↔ belongs W Y ∧ groundBits Q S w W := by
    simp only [hD,realize_groundBits]
    rfl
  obtain ⟨G,hG,he⟩ := ground_uniformize D (groundBitsF 0 1 2 5 ⊓ groundBitTransportF 3 5 4)
    ![P,R,w,F] (by
      intro W hw
      simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitTransport]
      exact hf.proj.lift_bits ho ((hd W).mp hw).2)
  simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitTransport] at he
  obtain ⟨Z,hZ,_⟩ := hG.range
  refine ⟨Z,?_,(hG.onto hZ).reverse.trans (hY.of_subset (fun _ h => ((hd _).mp h).1))⟩
  intro V hv hat p hp
  have ff : functionOn F P := ⟨Q,hf.proj.graph⟩
  obtain ⟨W,hw,hw'⟩ := hf.project_bits ho hv
    (fun i A hA r s a hr hs => hat i A hA r s a (ff.domain hr) (ff.domain hs)
      (hf.restrict.2 _ _ hr) (hf.restrict.2 _ _ hs))
  obtain ⟨a,ha,hpa,_⟩ := hf.proj.graph.2 p hp
  obtain ⟨c,hca,W',hwY,hw'',hag⟩ := hy W hw a ha
  obtain ⟨V',hV',_⟩ := hG.entry ((hd W').mpr ⟨hwY,hw''⟩)
  have h' : groundBits P R w V' ∧ groundBitTransport F V' W' := he W' V' hV'
  obtain ⟨q,hqp,hqc⟩ := hf.proj.lift hpa hca
  exact ⟨q,hqp,V',(hZ _).mpr ⟨W',hV'⟩,h'.1,
    hw'.agree h'.2 hf.proj ho hv hw hw'' hqc hag⟩

theorem groundBits.at_stage (hv : groundBits P R w V)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hc : groundChainBound P R K) :
    ∃ β, belongs β κ ∧ groundAtBits P β V := by
  obtain ⟨D,hD,_⟩ := hv.1.range
  have hw := h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal)
  have hd (A : M) (ha : belongs A D) : groundRegular P R A := by
    obtain ⟨i,hi⟩ := (hD A).mp ha
    exact hv.2 i A hi
  obtain ⟨β,hβ,he⟩ := h.localize ht hh hr ho hc ((hv.1.onto hD).reverse.weaken hw) hd
  obtain ⟨Q,S,b,F,hf⟩ := h.prefixStage ht hh hr hβ
  refine ⟨β,hβ,fun i A hi p q a hp hq hpa hqa => ?_⟩
  have dep := (he β hβ (fun _ h => h) Q S b F hf A ((hD A).mpr ⟨i,hi⟩)).1
  exact dep p q a ((hf.restrict.at_iff hh hp a).mpr hpa) ((hf.restrict.at_iff hh hq a).mpr hqa)

theorem groundLabeled.final_cover (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hp : groundProper P R w) :
    ∃ Y, groundBitCover P R w Y ∧ embeds Y κ := by
  obtain ⟨G,hG,he⟩ := ground_uniformize κ (groundStageBitCoverF 0 1 2 4 5 ⊓ embedsF 5 3)
    ![P,R,w,K] (by
      intro β hβ
      obtain ⟨Q,S,b,F,hf⟩ := h.prefixStage ht hh hr hβ
      obtain ⟨Y,hy,hY⟩ := hl.prefix_cover h ht hh hr ho hp hβ hf
      simp only [BoundedFormula.realize_inf,realize_groundStageBitCover,realize_embeds]
      exact hf.stage_cover ho hy hY)
  simp only [BoundedFormula.realize_inf,realize_groundStageBitCover,realize_embeds] at he
  obtain ⟨D,hD,_⟩ := hG.range
  obtain ⟨Y,hY⟩ := ground_union D
  have hK := h.second.cardinal.1.1 _ (h.second.above h.first.cardinal.1)
  have hw := h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal)
  have size := h.second.cardinal.1.indexSize h.omega (fun x hx => hK x (hw x hx))
  refine ⟨Y,?_,size.union (embeds.refl κ) hG ?_ ?_⟩
  · intro V hv p hp'
    obtain ⟨β,hβ,hat⟩ := hv.at_stage h ht hh hr ho (hl.chain h ht hh hr ho hp)
    obtain ⟨Z,hZ,_⟩ := hG.entry hβ
    have hcov : groundStageBitCover P R w β Z := (he β Z hZ).1
    obtain ⟨q,hq,W,hwZ,hW,ha⟩ := hcov V hv hat p hp'
    exact ⟨q,hq,W,(hY W).mpr ⟨Z,(hD Z).mpr ⟨β,hZ⟩,hwZ⟩,hW,ha⟩
  · exact fun i _ Z hZ => (show embeds Z K from (he i Z hZ).2).weaken hK
  · intro W hW
    obtain ⟨Z,hZ,hWZ⟩ := (hY W).mp hW
    obtain ⟨i,hi⟩ := (hD Z).mp hZ
    exact ⟨i,hG.domain hi,Z,hi,hWZ⟩

end Michael.Internal
