module

public import Michael.Forcing.GroundMatching

/-!
# Countable diagrams of coordinate decisions

A record assigns a label k to the triple (n,i,m) when the m-th
condition decides the letter of the n-th condition at i. Only active
coordinates below the cut are recorded. Agreement of the records
implies the one-sided matching hypothesis.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R T C w B K κ I L i β f g p p' q q' E z : M}

def groundTriple (u n i m : M) : Prop := ∃ v, pairCode v n i ∧ pairCode u v m

def groundTripleF (u a i m : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) a.castSucc i.castSucc ⊓
    pairCodeF u.castSucc (Fin.last n) m.castSucc)

theorem realize_groundTriple (u a i m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTripleF u a i m).Realize e v ↔ groundTriple (v u) (v a) (v i) (v m) := by
  simp only [groundTripleF,groundTriple,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,Fin.snoc_castSucc,Fin.snoc_last]

def groundRecord (E n i m k : M) : Prop := ∃ u, groundTriple u n i m ∧ graphAt E u k

def groundRecordF (E a i m k : Fin n) : Code n :=
  exQ (groundTripleF (Fin.last n) a.castSucc i.castSucc m.castSucc ⊓
    graphAtF E.castSucc (Fin.last n) k.castSucc)

theorem realize_groundRecord (E a i m k : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRecordF E a i m k).Realize e v ↔ groundRecord (v E) (v a) (v i) (v m) (v k) := by
  simp only [groundRecordF,groundRecord,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundTriple,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

def groundRecordsBelow (E R f q n i : M) : Prop :=
  ∀ r, graphAt R r q → ∃ m d k,
    graphAt f m d ∧ groundCompatible R r d ∧ groundRecord E n i m k

def groundRecordsBelowF (E R f q a i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc
  let r := (Fin.last n).castSucc.castSucc.castSucc
  let m := (Fin.last (n+1)).castSucc.castSucc
  let d := (Fin.last (n+2)).castSucc
  let k := Fin.last (n+3)
  allQ (impQ (graphAtF R.castSucc (Fin.last n) q.castSucc)
    (exQ (exQ (exQ (graphAtF (l f) m d ⊓ (groundCompatibleF (l R) r d ⊓
      groundRecordF (l E) (l a) (l i) m k))))))

theorem realize_groundRecordsBelow (E R f q b i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRecordsBelowF E R f q b i).Realize e v ↔
      groundRecordsBelow (v E) (v R) (v f) (v q) (v b) (v i) := by
  simp only [groundRecordsBelowF,groundRecordsBelow,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundRecord,realize_graphAt,realize_groundCompatible,Fin.snoc_castSucc,Fin.snoc_last]

def groundRecordsTrue (E L f p n i : M) : Prop :=
  ∀ m d k, graphAt f m d → groundRecord E n i m k →
    groundActive p i ∧ groundCoordinateDecision L i p d k

def groundRecordsTrueF (E L f p a i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let m := (Fin.last n).castSucc.castSucc
  let d := (Fin.last (n+1)).castSucc
  let k := Fin.last (n+2)
  allQ (allQ (allQ (impQ (graphAtF (l f) m d) (impQ (groundRecordF (l E) (l a) (l i) m k)
    (groundActiveF (l p) (l i) ⊓ groundCoordinateDecisionF (l L) (l i) (l p) d k)))))

theorem realize_groundRecordsTrue (E L f p b i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRecordsTrueF E L f p b i).Realize e v ↔
      groundRecordsTrue (v E) (v L) (v f) (v p) (v b) (v i) := by
  simp only [groundRecordsTrueF,groundRecordsTrue,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundActive,
    realize_groundRecord,realize_graphAt,realize_groundCoordinateDecision,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundDiagram (L R f q β E : M) : Prop :=
  ∀ n p, graphAt f n p → ∀ i, belongs i β →
    (groundActive p i → groundRecordsBelow E R f q n i) ∧ groundRecordsTrue E L f p n i

def groundDiagramF (L R f q β E : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let a := (Fin.last n).castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc
  let i := Fin.last (n+2)
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (allQ (impQ (belongsF i (l β))
      (impQ (groundActiveF p i) (groundRecordsBelowF (l E) (l R) (l f) (l q) a i) ⊓
        groundRecordsTrueF (l E) (l L) (l f) p a i)))))

theorem realize_groundDiagram (L R f q β E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundDiagramF L R f q β E).Realize e v ↔
      groundDiagram (v L) (v R) (v f) (v q) (v β) (v E) := by
  simp only [groundDiagramF,groundDiagram,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_groundActive,
    realize_groundRecordsBelow,realize_graphAt,realize_groundRecordsTrue,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundDiagramOf (P R L w β z p E : M) : Prop :=
  ∃ f q, graphAt R q p ∧ functionGraph f w P ∧ graphAt f z p ∧ groundDiagram L R f q β E

def groundDiagramOfF (P R L w β z p E : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let f := (Fin.last n).castSucc
  let q := Fin.last (n+1)
  exQ (exQ (graphAtF (l R) q (l p) ⊓ (functionGraphF f (l w) (l P) ⊓
    (graphAtF f (l z) (l p) ⊓ groundDiagramF (l L) (l R) f q (l β) (l E)))))

theorem realize_groundDiagramOf (P R L w β z p E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundDiagramOfF P R L w β z p E).Realize e v ↔
      groundDiagramOf (v P) (v R) (v L) (v w) (v β) (v z) (v p) (v E) := by
  simp only [groundDiagramOfF,groundDiagramOf,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_functionGraph,realize_graphAt,
    realize_groundDiagram,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundTriple.inj {u a b c x y z : M} (h : groundTriple u a b c)
    (h' : groundTriple u x y z) : a = x ∧ b = y ∧ c = z := by
  obtain ⟨v,hv,hp⟩ := h
  obtain ⟨v',hv',hp'⟩ := h'
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact ⟨(hv.inj hv').1,(hv.inj hv').2,rfl⟩

theorem groundDiagram.twins (h : groundDiagram L R f q β E) (h' : groundDiagram L R g q' β E)
    (hf : functionGraph f w P) (hg : functionGraph g w P) (hq' : graphAt R q' q') :
    groundTwins L R f g q β := by
  intro n p p' hp hp' i hi ha r hr
  obtain ⟨m,d,k,hd,_,he⟩ := (h' n p' hp' i hi).1 ha q' hq'
  obtain ⟨t,_,ht,_⟩ := hf.2 m ((show functionOn g w from ⟨P,hg⟩).domain hd)
  have ha' := ((h n p hp i hi).2 m t k ht he).1
  obtain ⟨a,u,b,hu,hc,hb⟩ := (h n p hp i hi).1 ha' r hr
  obtain ⟨u',_,hu',_⟩ := hg.2 a ((show functionOn f w from ⟨P,hf⟩).domain hu)
  exact ⟨a,u,u',b,hu,hu',hc,((h n p hp i hi).2 a u b hu hb).2,
    ((h' n p' hp' i hi).2 a u' b hu' hb).2⟩

theorem groundDiagramOf.common_prefix (h : groundDiagramOf P R L w β z p E)
    (h' : groundDiagramOf P R L w β z p' E)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hβ : belongs β κ) :
    ∃ r, belongs r P ∧ groundHistoryLE T β r p ∧ groundHistoryLE T β r p' := by
  obtain ⟨f,q,hq,hf,hp,hd⟩ := h
  obtain ⟨g,q',hq',hg,hp',hd'⟩ := h'
  have hqq := ho.1 _ (ho.2.1 _ _ hq).1
  have twins := hd.twins hd' hf hg (ho.1 _ (ho.2.1 _ _ hq').1)
  have hle : groundHistoryLE T β q p := fun i hi =>
    ((hr.at_iff q p).mp hq).2.2 i (hs.second.cardinal.1.1 _ hβ _ hi)
  exact ⟨q,(ho.2.1 _ _ hq).1,hle,
    twins.matching hs ht hh hr ho hl hf hg hβ z p p' q hp hp' hqq hle⟩

end Michael.Internal
