module

public import Michael.First.GroundLabelRun

/-!
# Descendants and the closed family below a fusion state

Reachability is the least successor-closed family containing the state,
computed in the model. This also handles nonstandard path lengths.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelEdge (F x j y : M) : Prop :=
  ∃ C f, atomLookup F x C f ∧ graphAt f j y

def groundLabelEdgeF (F x j y : Fin n) : Code n :=
  exQ (exQ (atomLookupF F.castSucc.castSucc x.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1)) ⊓ graphAtF (Fin.last (n+1)) j.castSucc.castSucc y.castSucc.castSucc))

theorem realize_groundLabelEdge (F x j y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelEdgeF F x j y).Realize env vec ↔ groundLabelEdge (vec F) (vec x) (vec j) (vec y)
      := by
  simp only [groundLabelEdgeF, groundLabelEdge, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_atomLookup, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelForward (F T : M) : Prop :=
  ∀ x j y, belongs x T → groundLabelEdge F x j y → belongs y T

def groundLabelForwardF (F T : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (allQ (allQ (impQ (belongsF (Fin.last n).castSucc.castSucc (l3 T)) (impQ (groundLabelEdgeF
    (l3 F) (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))) (belongsF
    (Fin.last (n+2)) (l3 T))))))

theorem realize_groundLabelForward (F T : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelForwardF F T).Realize env vec ↔ groundLabelForward (vec F) (vec T) := by
  simp only [groundLabelForwardF, groundLabelForward, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_groundLabelEdge, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelReach (F x y : M) : Prop :=
  ∀ T, belongs x T → groundLabelForward F T → belongs y T

def groundLabelReachF (F x y : Fin n) : Code n :=
  allQ (impQ (belongsF x.castSucc (Fin.last n)) (impQ (groundLabelForwardF F.castSucc (Fin.last
    n)) (belongsF y.castSucc (Fin.last n))))

theorem realize_groundLabelReach (F x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReachF F x y).Realize env vec ↔ groundLabelReach (vec F) (vec x) (vec y) := by
  simp only [groundLabelReachF, groundLabelReach, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_groundLabelForward, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelPieces (F x U : M) : Prop :=
  ∀ z, belongs z U ↔ ∃ y C f, groundLabelReach F x y ∧ atomLookup F y C f ∧ belongs z C

def groundLabelPiecesF (F x U : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) U.castSucc) (exQ (exQ (exQ (groundLabelReachF (l4 F) (l4 x)
    (Fin.last (n+1)).castSucc.castSucc ⊓ (atomLookupF (l4 F) (Fin.last (n+1)).castSucc.castSucc
    (Fin.last (n+2)).castSucc (Fin.last (n+3)) ⊓ belongsF (l3 (Fin.last n)) (Fin.last
    (n+2)).castSucc))))))

theorem realize_groundLabelPieces (F x U : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPiecesF F x U).Realize env vec ↔ groundLabelPieces (vec F) (vec x) (vec U) := by
  simp only [groundLabelPiecesF, groundLabelPieces, allQ, iffQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_groundLabelReach, realize_atomLookup, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelCone (w X F x Q : M) : Prop :=
  ∃ U, groundLabelPieces F x U ∧ groundLabelHull w X U Q

def groundLabelConeF (w X F x Q : Fin n) : Code n :=
  exQ (groundLabelPiecesF F.castSucc x.castSucc (Fin.last n) ⊓ groundLabelHullF w.castSucc
    X.castSucc (Fin.last n) Q.castSucc)

theorem realize_groundLabelCone (w X F x Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelConeF w X F x Q).Realize env vec ↔ groundLabelCone (vec w) (vec X) (vec F) (vec x)
      (vec Q) := by
  simp only [groundLabelConeF, groundLabelCone, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelPieces, realize_groundLabelHull, Fin.snoc_last,
    Fin.snoc_castSucc]

variable {w A d X D H E S J L F C P Q V G v j k s t x y f b i z U : M}

theorem groundLabelReach.refl (F x : M) : groundLabelReach F x x := fun _ hx _ => hx

theorem groundLabelReach.trans (h : groundLabelReach F x y) (h' : groundLabelReach F y z) :
    groundLabelReach F x z := fun T hx ht => h' T (h T hx ht) ht

theorem groundLabelEdge.reach (h : groundLabelEdge F x j y) : groundLabelReach F x y :=
  fun _ hx ht => ht x j y hx h

theorem groundLabelPieces.terminal (hp : groundLabelPieces F x U) (hr : groundLabelReach F x y)
    (hy : atomLookup F y C f) : isSubset C U :=
  fun z hz => (hp z).mpr ⟨y,C,f,hr,hy,hz⟩

theorem groundLabelPieces.mono (hp : groundLabelPieces F x U) (hq : groundLabelPieces F y V)
    (hr : groundLabelReach F x y) : isSubset V U := by
  intro z hz
  obtain ⟨a,C,f,ha,hC,hz⟩ := (hq _).mp hz
  exact hp.terminal (hr.trans ha) hC z hz

theorem groundLabelRun.row (h : groundLabelRun w A d X D H E S J L F) (hx : belongs x S) :
    ∃ C f, atomLookup F x C f := by
  obtain ⟨b,hb,_⟩ := h.rows.entry hx
  obtain ⟨_,_,_,_,_,_,_,_,C,f,hb',_⟩ := h.chosen _ _ hb
  exact ⟨C,f,b,hb',hb⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelRun.info (h : groundLabelRun w A d X D H E S J L F)
    (ht : groundLabelTag x P v i) (he : atomLookup F x C f) :
    groundLabelCenter w A d X v P C ∧ functionGraph f w S ∧
      ∃ G k, graphAt L i G ∧ isSuccessor i k ∧
        ∀ j y, graphAt f j y → groundLabelNext J D H G P C k j y := by
  obtain ⟨b,hb,hx⟩ := he
  obtain ⟨_,_,_,ht',G,k,hg,hk,_,_,hb',hc,hf,hn⟩ := h.chosen _ _ hx
  obtain ⟨rfl,rfl,rfl⟩ := ht.inj ht'
  obtain ⟨rfl,rfl⟩ := hb.inj hb'
  exact ⟨hc,hf,G,k,hg,hk,hn⟩

theorem groundLabelRun.children (h : groundLabelRun w A d X D H E S J L F)
    (he : atomLookup F x C f) : functionGraph f w S := by
  obtain ⟨_,_,_,ht,_⟩ := (h.states x).mp (h.rows.domain he.choose_spec.2)
  exact (h.info ht he).2.1

theorem groundLabelRun.forward (h : groundLabelRun w A d X D H E S J L F) :
    groundLabelForward F S := by
  rintro x j y _ ⟨C,f,hf,hy⟩
  have hg := h.children hf
  exact hg.value (functionOn.domain (f := f) (A := w) ⟨S,hg⟩ hy) hy

theorem groundLabelRun.edge (h : groundLabelRun w A d X D H E S J L F)
    (ht : groundLabelTag x P v i) (he : groundLabelEdge F x j y) :
    ∃ Q t k G, groundLabelTag y Q t k ∧ isSuccessor i k ∧ graphAt L i G ∧
      belongs Q H ∧ belongs Q G ∧ isSubset Q P := by
  obtain ⟨C,f,hf,hy⟩ := he
  obtain ⟨_,_,G,k,hg,hk,hn⟩ := h.info ht hf
  obtain ⟨_,t,Q,_,ht',_,hq,hq',hle,_⟩ := hn _ _ hy
  exact ⟨Q,t,k,G,ht',hk,hg,hq,hq',hle⟩

theorem groundLabelRun.split (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (hr : groundLabelReach F x y) :
    y = x ∨ ∃ j z, groundLabelEdge F x j z ∧ groundLabelReach F z y := by
  let φ : Code 3 := sameF 2 0 ⊔ exQ (exQ (groundLabelEdgeF 1 0 3 4 ⊓
    groundLabelReachF 1 4 2))
  obtain ⟨T,hT⟩ := ground_separate S φ ![x,F]
  have mem (u : M) : belongs u T ↔ belongs u S ∧
      (u = x ∨ ∃ j z, groundLabelEdge F x j z ∧ groundLabelReach F z u) := by
    simp only [hT,φ,BoundedFormula.realize_sup,exQ,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,realize_same,realize_groundLabelEdge,realize_groundLabelReach]
    rfl
  suffices belongs y T from ((mem y).mp this).2
  apply hr T ((mem _).mpr ⟨hx,.inl rfl⟩)
  intro u j v hu he
  obtain ⟨hu,hcase⟩ := (mem u).mp hu
  refine (mem v).mpr ⟨h.forward _ _ _ hu he,.inr ?_⟩
  rcases hcase with rfl | ⟨k,z,hk,hz⟩
  · exact ⟨j,v,he,.refl _ _⟩
  · exact ⟨k,z,hk,hz.trans he.reach⟩

theorem groundLabelRun.below (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (ht : groundLabelTag x P v i) (hr : groundLabelReach F x y) :
    ∃ Q t k, groundLabelTag y Q t k ∧ isSubset Q P := by
  let φ : Code 2 := exQ (exQ (exQ (groundLabelTagF 1 2 3 4 ⊓ isSubsetF 2 0)))
  obtain ⟨T,hT⟩ := ground_separate S φ ![P]
  have mem (u : M) : belongs u T ↔ belongs u S ∧
      ∃ Q t k, groundLabelTag u Q t k ∧ isSubset Q P := by
    simp only [hT,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundLabelTag,realize_isSubset]
    rfl
  suffices belongs y T from ((mem y).mp this).2
  apply hr T ((mem _).mpr ⟨hx,P,v,i,ht,fun _ h => h⟩)
  intro u j a hu he
  obtain ⟨hu,Q,t,k,ht',hqp⟩ := (mem u).mp hu
  obtain ⟨B,b,l,_,ha,_,_,_,_,hle⟩ := h.edge ht' he
  exact (mem a).mpr ⟨h.forward _ _ _ hu he,B,b,l,ha,fun z hz => hqp z (hle z hz)⟩

theorem groundLabelRun.terminal (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (ht : groundLabelTag x P v i) (hr : groundLabelReach F x y)
    (he : atomLookup F y C f) : isSubset C P := by
  obtain ⟨_,_,_,ht',hle⟩ := h.below hx ht hr
  exact fun z hz => hle z ((h.info ht' he).1.1 z hz)

theorem groundLabelRun.pieces_below (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (ht : groundLabelTag x P v i) (hp : groundLabelPieces F x U) :
    isSubset U P := by
  intro z hz
  obtain ⟨y,C,f,hr,hf,hz⟩ := (hp z).mp hz
  exact h.terminal hx ht hr hf z hz

theorem groundLabelRun.pieces (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) : ∃ U, groundLabelPieces F x U := by
  obtain ⟨P,v,i,ht,_,_⟩ := (h.states x).mp hx
  let φ : Code 3 := exQ (exQ (exQ (groundLabelReachF 0 1 3 ⊓
    (atomLookupF 0 3 4 5 ⊓ belongsF 2 4))))
  obtain ⟨U,hU⟩ := ground_separate P φ ![F,x]
  refine ⟨U,fun z => ?_⟩
  simp only [hU,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundLabelReach,realize_atomLookup,realize_belongs]
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  obtain ⟨y,C,f,hr,hf,hz⟩ := hz
  exact h.terminal hx ht hr hf z hz

theorem groundLabelRun.cone (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) : ∃ Q, groundLabelCone w X F x Q := by
  obtain ⟨U,hu⟩ := h.pieces hx
  obtain ⟨Q,hq,_⟩ := ground_label_hull w X U
  exact ⟨Q,U,hu,hq⟩

theorem groundLabelRun.cone_below (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (ht : groundLabelTag x P v i) (hq : groundLabelCone w X F x Q) :
    isSubset Q P := by
  obtain ⟨U,hu,hh⟩ := hq
  exact hh.minimal ((h.carrier _).mp (h.states.info hx ht).1).1 (h.pieces_below hx ht hu)

end Michael.Internal
