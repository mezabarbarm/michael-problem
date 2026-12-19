module

public import Michael.Model.GroundDiagramState

/-!
# A set of all legal tagged states

Tags allow the same pair of prefix and thread to occur at different
times. The cut is a function of the tag; no external recursion or
choice of a safe future path is required to form the vertex set.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w U S L b B W H J A D E F δ : M}

theorem groundDiagramNode.vertices (hj : functionGraph J w δ) (ha : functionOn A w) :
    ∃ X N C, functionGraph C X δ ∧
      (∀ x, belongs x X → ∃ n i p v, belongs n w ∧ graphAt N n x ∧ graphAt C x i ∧
        groundDiagramLabel x n p v ∧ groundDiagramNode w U S L b B W H J A D E F n i p v) ∧
      (∀ n i p v, belongs n w → groundDiagramNode w U S L b B W H J A D E F n i p v →
        ∃ x, belongs x X ∧ graphAt N n x ∧ graphAt C x i ∧ groundDiagramLabel x n p v) ∧
      (∀ n x, graphAt N n x → ∃ p v, groundDiagramLabel x n p v) := by
  have hon : functionOn J w := ⟨δ,hj⟩
  obtain ⟨R,hR,_⟩ := ha.range
  obtain ⟨P,hP⟩ := ground_union R
  obtain ⟨PS,hPS,_⟩ := ground_product P S
  obtain ⟨Z,hZ⟩ := ground_powerset PS
  obtain ⟨PZ,hPZ,_⟩ := ground_product P Z
  obtain ⟨Y,hY,_⟩ := ground_product w PZ
  obtain ⟨X,hX⟩ := ground_separate Y
    (exQ (exQ (exQ (exQ (belongsF 14 0 ⊓ (groundDiagramLabelF 13 14 16 17 ⊓
      groundDiagramNodeF 0 1 2 3 4 5 6 7 8 9 10 11 12 14 15 16 17))))))
    ![w,U,S,L,b,B,W,H,J,A,D,E,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_groundDiagramLabel,realize_groundDiagramNode] at hX
  change ∀ x, belongs x X ↔ belongs x Y ∧ ∃ n i p v, belongs n w ∧
    groundDiagramLabel x n p v ∧ groundDiagramNode w U S L b B W H J A D E F n i p v at hX
  obtain ⟨N,hN⟩ := groundLocalRequest.relation w X
    (exQ (exQ (groundDiagramLabelF 1 0 2 3))) (default : Fin 0 → M)
  simp only [exQ,BoundedFormula.realize_ex,realize_groundDiagramLabel] at hN
  change ∀ n x, graphAt N n x ↔ belongs n w ∧ belongs x X ∧ ∃ p v, groundDiagramLabel x n p v at hN
  obtain ⟨C,hC,hC'⟩ := ground_uniformize X (exQ (graphAtF 0 4 2 ⊓ graphAtF 1 4 3))
    ![N,J] (by
      intro x hx
      obtain ⟨_,n,i,p,v,hn,hl,_,_,_,_,hi,_⟩ := (hX x).mp hx
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ⟨i,n,(hN _ _).mpr ⟨hn,hx,p,v,hl⟩,hi⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hC'
  change ∀ x i, graphAt C x i → ∃ n, graphAt N n x ∧ graphAt J n i at hC'
  have obs (x n i p v : M) (hx : belongs x X) (hl : groundDiagramLabel x n p v)
      (hi : graphAt J n i) : graphAt C x i := by
    obtain ⟨j,hj',_⟩ := hC.entry hx
    obtain ⟨m,hm,hmj⟩ := hC' x j hj'
    obtain ⟨_,_,q,t,hq⟩ := (hN m x).mp hm
    obtain rfl := (hl.inj hq).1
    exact hon.single hmj hi ▸ hj'
  refine ⟨X,N,C,hC.bounded_by ?_,?_,?_,fun n x h => ((hN n x).mp h).2.2⟩
  · intro x i h
    obtain ⟨n,_,hi⟩ := hC' x i h
    exact hj.value (hon.domain hi) hi
  · intro x hx
    obtain ⟨_,n,i,p,v,hn,hl,hs⟩ := (hX x).mp hx
    refine ⟨n,i,p,v,hn,(hN _ _).mpr ⟨hn,hx,p,v,hl⟩,?_,hl,hs⟩
    obtain ⟨_,_,_,_,hi,_⟩ := hs
    exact obs x n i p v hx hl hi
  · intro n i p v hn hs
    obtain ⟨z,hz⟩ := pairCode_exists p v
    obtain ⟨x,hx⟩ := pairCode_exists n z
    have hl : groundDiagramLabel x n p v := ⟨z,hx,hz⟩
    have hxX : belongs x X := by
      refine (hX x).mpr ⟨?_,n,i,p,v,hn,hl,hs⟩
      obtain ⟨P',_,_,_,_,hP',_,_,_,X',hp,_,hX',_,_,ht,_⟩ := hs
      have sub : isSubset P' P := fun y hy => (hP y).mpr ⟨P',(hR _).mpr ⟨n,hP'⟩,hy⟩
      refine (hY x).mpr ⟨n,hn,z,(hPZ z).mpr ⟨p,sub p hp,v,(hZ _).mpr ?_,hz⟩,hx⟩
      intro e he
      obtain ⟨a,ha',y,hy,hpair⟩ := ht.1 e he
      exact (hPS e).mpr ⟨a,sub a ha',y,hX' _ hy,hpair⟩
    obtain ⟨_,_,_,_,hi,_⟩ := hs
    exact ⟨x,hxX,(hN _ _).mpr ⟨hn,hxX,p,v,hl⟩,obs x n i p v hxX hl hi,hl⟩

end Michael.Internal
