module

public import Michael.Forcing.GroundBitMatching

/-!
# At most omega one many reals at every proper prefix

A countable coordinate diagram together with its two bit relations
admits an internal code in a set of size at most K. Pick a single
regular graph for each realized code. The master for any given graph
forces agreement with the chosen representative on a stronger prefix.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q S F w V W D f A B a b K κ I C T L β E X Y Z : M}

/-- A representative is required to realize the marked diagram.
It need not be generic for the extra bit tests. -/
def groundBitDiagram (P R Q S F w L β u V : M) : Prop :=
  groundBits Q S w V ∧ ∃ E X Y f q, groundTriple u E X Y ∧ functionGraph f w P ∧
    belongs q P ∧ groundDiagram L R f q β E ∧ groundBitMarks w S F V f X Y

def groundBitDiagramF (P R Q S F w L β u V : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc
  let E := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let X := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let Y := (Fin.last (n+2)).castSucc.castSucc
  let f := (Fin.last (n+3)).castSucc
  let q := Fin.last (n+4)
  groundBitsF Q S w V ⊓ exQ (exQ (exQ (exQ (exQ (groundTripleF (l u) E X Y ⊓
    (functionGraphF f (l w) (l P) ⊓ (belongsF q (l P) ⊓
      (groundDiagramF (l L) (l R) f q (l β) E ⊓ groundBitMarksF (l w) (l S) (l F) (l V) f X Y))))))))

theorem realize_groundBitDiagram (P R Q S F w L β u V : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitDiagramF P R Q S F w L β u V).Realize e v ↔
      groundBitDiagram (v P) (v R) (v Q) (v S) (v F) (v w) (v L) (v β) (v u) (v V) := by
  simp only [groundBitDiagramF,groundBitDiagram,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundBits,realize_groundTriple,
    realize_functionGraph,realize_belongs,realize_groundDiagram,realize_groundBitMarks,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundIndexSystem.marked_space (h : groundIndexSystem w B K κ I C)
    (hβ : belongs β κ) :
    ∃ H D N, groundDiagramSpace w β K H ∧ groundProduct D w w ∧ embeds N K ∧
      ∀ E X Y, isSubset E H → embeds E w → isSubset X D → isSubset Y D →
        ∃ u, belongs u N ∧ groundTriple u E X Y := by
  obtain ⟨H,hH,hh⟩ := h.diagram_space hβ
  obtain ⟨D,hD,hd⟩ := h.omega.indexSize.2
  obtain ⟨J,hJ⟩ := ground_powerset H
  obtain ⟨M0,he⟩ := ground_separate J (embedsF 1 0) ![w]
  have hM (E : M) : belongs E M0 ↔ isSubset E H ∧ embeds E w := by
    simp only [he,hJ,realize_embeds]
    rfl
  obtain ⟨U,hU⟩ := ground_powerset D
  have hu := h.powersets_small hd hU
  have hm := h.countable_subsets hh (X := M0) (fun E he => (hM E).mp he)
  obtain ⟨A,ha,_⟩ := ground_product M0 U
  obtain ⟨N,hn,_⟩ := ground_product A U
  refine ⟨H,D,N,hH,hD,h.size.product (h.size.product hm hu ha) hu hn,?_⟩
  intro E X Y he hw hx hy
  obtain ⟨a,ha'⟩ := pairCode_exists E X
  obtain ⟨u,hu'⟩ := pairCode_exists a Y
  have hma := (ha a).mpr ⟨E,(hM E).mpr ⟨he,hw⟩,X,(hU X).mpr hx,ha'⟩
  exact ⟨u,(hn u).mpr ⟨a,hma,Y,(hU Y).mpr hy,hu'⟩,a,ha',hu'⟩

theorem ground_bit_representatives (P R Q S F w L β : M) {N : M} (hn : embeds N K) :
    ∃ Y, embeds Y K ∧ ∀ u, belongs u N → ∀ V, groundBitDiagram P R Q S F w L β u V →
      ∃ W, belongs W Y ∧ groundBitDiagram P R Q S F w L β u W := by
  let φ : Code 10 := groundBitDiagramF 0 1 2 3 4 5 6 7 8 9
  let v := ![P,R,Q,S,F,w,L,β]
  have eq (u V : M) : φ.Realize default (Fin.snoc (Fin.snoc v u) V) ↔
      groundBitDiagram P R Q S F w L β u V := realize_groundBitDiagram _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨D,hD⟩ := ground_separate N (exQ φ) v
  simp only [exQ,BoundedFormula.realize_ex,eq] at hD
  obtain ⟨G,hG,he⟩ := ground_uniformize D φ v (by
    intro u hu
    simp only [eq]
    exact ((hD u).mp hu).2)
  simp only [eq] at he
  obtain ⟨Y,hy,_⟩ := hG.range
  have hsub : isSubset D N := fun u hu => ((hD u).mp hu).1
  refine ⟨Y,(hG.onto hy).reverse.trans (hn.of_subset hsub),fun u hu V hv => ?_⟩
  obtain ⟨W,hw,_⟩ := hG.entry ((hD u).mpr ⟨hu,V,hv⟩)
  exact ⟨W,(hy W).mpr ⟨u,hw⟩,he u W hw⟩

theorem groundLabeled.prefix_cover (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hp : groundProper P R w) (hβ : belongs β κ)
    (hF : groundPrefixStage P R T C w β Q S b F) :
    ∃ Y, groundBitCover Q S w Y ∧ embeds Y K := by
  obtain ⟨H,D,N,hH,hD,hn,hspace⟩ := h.marked_space hβ
  obtain ⟨Y,hy,rep⟩ := ground_bit_representatives P R Q S F w L β hn
  refine ⟨Y,?_,hy⟩
  intro V hv a ha
  obtain ⟨p,hpP,hpa⟩ := hF.onto.2 a ha
  obtain ⟨E,he,he',he''⟩ := hv.tests ho hF.proj
  obtain ⟨z,_,hz⟩ := h.omega.1.1
  obtain ⟨f,q,U,hq,hf,_,hm,hm',hu⟩ := hl.master_list h ht hh hr ho hp hpP hz he he'
  have hmb : groundListMaster L R K f q β := fun n s hsn i hi =>
    hm n s hsn i (h.second.cardinal.1.1 _ hβ _ hi)
  obtain ⟨A,hA,hA',hdiag⟩ := hmb.diagram hh h.omega hf hH
  obtain ⟨X,Z,hX,hZ,hmarks⟩ := ground_bit_marks hf hD S F V
  obtain ⟨u,hun,htr⟩ := hspace A X Z hA hA' hX hZ
  have hqP := (ho.2.1 _ _ hq).1
  obtain ⟨W,hw,hw',A',X',Z',g,q',htr',hg,hq',hdiag',hmarks'⟩ :=
    rep u hun V ⟨hv,A,X,Z,f,q,htr,hf,hqP,hdiag,hmarks⟩
  obtain ⟨rfl,rfl,rfl⟩ := htr.inj htr'
  obtain ⟨c,_,hqc,_⟩ := hF.proj.graph.2 q hqP
  have twins := hdiag.twins hdiag' hf hg (ho.1 q' hq')
  exact ⟨c,hF.proj.mono hqc hpa hq,W,hw,hw',twins.bit_agree h ht hh hr ho hl hf hg
    hβ hF hqc hv hw' hm' hu he'' hmarks hmarks'⟩

theorem groundLabeled.prefix_continuum (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hp : groundProper P R w) (hβ : belongs β κ)
    (hF : groundPrefixStage P R T C w β Q S b F)
    {G : Set M} (hg : GroundGeneric Q S G) {D : hg.Extension hF.order.preorder}
    (hd : powerSet D (hg.embed hF.order w)) : embeds D (hg.embed hF.order K) := by
  obtain ⟨Y,hy,hy'⟩ := hl.prefix_cover h ht hh hr ho hp hβ hF
  exact hy.powerset hg hF.order hy' hd

end Michael.Internal
