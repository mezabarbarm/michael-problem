module

public import Michael.Ultra.GroundTreeCore

/-!
# Unavoidable values at a stem

A label occurs at every node of a condition deciding it. A value is
unavoidable at t if no set of nodes containing t can keep splitting
while avoiding that value. For a finite row at least one value is
unavoidable, since otherwise finitely many avoiding sets give a tree
without any deciding extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w L P R T B W i y z s t H : M}

def groundTreeLabel (R T B W i y t : M) : Prop :=
  ∃ Q, groundDecision R T B W i Q y ∧ belongs t Q

def groundTreeLabelF (R T B W i y t : Fin n) : Code n :=
  exQ (groundDecisionF R.castSucc T.castSucc B.castSucc W.castSucc i.castSucc
    (Fin.last n) y.castSucc ⊓ belongsF t.castSucc (Fin.last n))

theorem realize_groundTreeLabel (R T B W i y t : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTreeLabelF R T B W i y t).Realize e v ↔
      groundTreeLabel (v R) (v T) (v B) (v W) (v i) (v y) (v t) := by
  simp only [groundTreeLabelF,groundTreeLabel,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundDecision,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundTreeAvoid (Ω U R T B W i y H : M) : Prop :=
  isSubset H T ∧ groundSustained Ω U H ∧
    ∀ t, belongs t H → ¬groundTreeLabel R T B W i y t

def groundTreeAvoidF (Ω U R T B W i y H : Fin n) : Code n :=
  isSubsetF H T ⊓ (groundSustainedF Ω U H ⊓ allQ
    (impQ (belongsF (Fin.last n) H.castSucc) (notQ (groundTreeLabelF R.castSucc T.castSucc
      B.castSucc W.castSucc i.castSucc y.castSucc (Fin.last n)))))

theorem realize_groundTreeAvoid (Ω U R T B W i y H : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTreeAvoidF Ω U R T B W i y H).Realize e v ↔
      groundTreeAvoid (v Ω) (v U) (v R) (v T) (v B) (v W) (v i) (v y) (v H) := by
  simp only [groundTreeAvoidF,groundTreeAvoid,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_inf,
    realize_isSubset,realize_groundSustained,realize_belongs,realize_groundTreeLabel,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundTreeReach (Ω U R T B W i y t : M) : Prop :=
  ¬ ∃ H, belongs t H ∧ groundTreeAvoid Ω U R T B W i y H

def groundTreeReachF (Ω U R T B W i y t : Fin n) : Code n :=
  notQ (exQ (belongsF t.castSucc (Fin.last n) ⊓ groundTreeAvoidF Ω.castSucc U.castSucc
    R.castSucc T.castSucc B.castSucc W.castSucc i.castSucc y.castSucc (Fin.last n)))

theorem realize_groundTreeReach (Ω U R T B W i y t : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTreeReachF Ω U R T B W i y t).Realize e v ↔
      groundTreeReach (v Ω) (v U) (v R) (v T) (v B) (v W) (v i) (v y) (v t) := by
  simp only [groundTreeReachF,groundTreeReach,notQ,exQ,BoundedFormula.realize_not,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_groundTreeAvoid,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundTreeLabel.reach (h : groundTreeLabel R T B W i y t) :
    groundTreeReach Ω U R T B W i y t :=
  fun ⟨_,ht,ha⟩ => ha.2.2 t ht h

variable [M ⊨ ZFC.theory]

theorem groundTreeLabel.unique (h : groundTreeLabel R T B W i y t)
    (h' : groundTreeLabel R T B W i z t) (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (hu : ultrafilterOn Ω U)
    (hd : groundDecisionRow R T B W i) : y = z := by
  obtain ⟨Q,hq,hqt⟩ := h
  obtain ⟨S,hs,hst⟩ := h'
  apply hd.1 Q y S z hq hs
  have hqp := ((hr.at_iff _ _).mp hq.1).1
  have hsp := ((hr.at_iff _ _).mp hs.1).1
  obtain ⟨_,hQ⟩ := (hp Q).mp hqp
  obtain ⟨_,hS⟩ := (hp S).mp hsp
  obtain ⟨Q',hQ',hq',_⟩ := hQ.prune hqt
  obtain ⟨S',hS',hs',_⟩ := hS.prune hst
  obtain ⟨D,hD,hd⟩ := hQ'.intersection hS' hu
  have hdp := (hp D).mpr ⟨t,hD⟩
  exact ⟨D,(hr.at_iff D Q).mpr ⟨hdp,hqp,fun x hx => hq' x (((hd x).mp hx).1)⟩,
    (hr.at_iff D S).mpr ⟨hdp,hsp,fun x hx => hs' x (((hd x).mp hx).2)⟩⟩

theorem groundUltraTree.meet_label (hT : groundUltraTree Ω w L U s T) (hw : omegaSet w)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionRow R T B W i) (hh : isSubset H T)
    (hs : groundSustained Ω U H) (ht : belongs t H) :
    ∃ u y, belongs u H ∧ groundTreeLabel R T B W i y u := by
  obtain ⟨S,hS,hsh⟩ := hT.core hw hh hs ht
  have hst := (hr.at_iff S T).mpr ⟨(hp S).mpr ⟨t,hS⟩,(hp T).mpr ⟨s,hT⟩,
    fun x hx => hh _ (hsh _ hx)⟩
  obtain ⟨Q,y,hqs,hq⟩ := hd.2 S hst
  obtain ⟨hqp,_,hsub⟩ := (hr.at_iff _ _).mp hqs
  obtain ⟨u,hQ⟩ := (hp Q).mp hqp
  exact ⟨u,y,hsh u (hsub _ hQ.1),Q,hq,hQ.1⟩

theorem groundUltraTree.reach {A : M} (hT : groundUltraTree Ω w L U s T) (hw : omegaSet w)
    (hu : ultrafilterOn Ω U) (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionRow R T B W i) (ha : groundPossibilities R T B W i A)
    (hfin : groundFinite A w) (ht : belongs t T) :
    ∃ a, belongs a A ∧ groundTreeReach Ω U R T B W i a t := by
  by_contra hn
  let φ : Code 10 := belongsF 7 9 ⊓ groundTreeAvoidF 0 1 2 3 4 5 6 8 9
  obtain ⟨F,hF,hF'⟩ := ground_uniformize A φ ![Ω,U,R,T,B,W,i,t] (by
    intro a ha
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundTreeAvoid]
    exact not_not.mp (fun h => hn ⟨a,ha,h⟩))
  have hit (a H : M) (h : graphAt F a H) : belongs t H ∧ groundTreeAvoid Ω U R T B W i a H := by
    have h' := hF' a H h
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundTreeAvoid] at h'
    exact h'
  obtain ⟨G,hG,_⟩ := hF.range
  obtain ⟨D,hD⟩ := ground_separate T (allQ (impQ (belongsF 2 0) (belongsF 1 2))) ![G]
  have hdi : groundIntersection D T G := by
    intro x
    simp only [hD,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs]
    rfl
  have hs : groundSustained Ω U D := by
    apply groundSustained.intersection hw hu (hfin.image (hF.onto hG)) _
      (fun x hx => (hT.2 x hx).2.2.2) hdi
    intro H hH
    obtain ⟨a,h⟩ := (hG H).mp hH
    exact (hit a H h).2.2.1
  have htd : belongs t D := by
    refine (hdi t).mpr ⟨ht,fun H hH => ?_⟩
    obtain ⟨a,h⟩ := (hG H).mp hH
    exact (hit a H h).1
  obtain ⟨u,a,hu,hlabel⟩ := hT.meet_label hw hp hr hd
    (fun x hx => ((hdi x).mp hx).1) hs htd
  have ha' : belongs a A := by
    obtain ⟨Q,hq,_⟩ := hlabel
    exact (ha a).mpr ⟨Q,hq⟩
  obtain ⟨H,hH,_⟩ := hF.entry ha'
  exact (hit a H hH).2.2.2 u (((hdi u).mp hu).2 H ((hG H).mpr ⟨a,hH⟩)) hlabel

end Michael.Internal
