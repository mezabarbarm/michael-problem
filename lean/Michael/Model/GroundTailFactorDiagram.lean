module

public import Michael.Model.GroundTailFactorChart
public import Michael.Model.GroundTailFactorAssemble
public import Michael.Model.GroundDiagramVertices

/-!
# From local tagged readings to a genuine quotient fusion program

The observation of a state is chosen internally for every legal state
simultaneously. No compatibility is needed between those choices: the
link between readings suffices for every choice of two observations.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w γ δ U S L b B W H J A D E F X f : M}

private def observationAtF : Code 7 :=
  exQ (exQ (exQ (exQ (exQ (groundDiagramLabelF 5 7 8 9 ⊓ (graphAtF 0 7 10 ⊓
    (graphAtF 1 7 11 ⊓ groundTailObservationF 2 3 4 10 11 8 9 6)))))))

omit [M ⊨ ZFC.theory] in
private theorem realize_observationAt (v : Fin 7 → M) :
    observationAtF.Realize default v ↔
      ∃ n p V R π, groundDiagramLabel (v 5) n p V ∧ graphAt (v 0) n R ∧ graphAt (v 1) n π ∧
        groundTailObservation (v 2) (v 3) (v 4) R π p V (v 6) := by
  simp only [observationAtF,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundDiagramLabel,realize_graphAt,realize_groundTailObservation]
  rfl

theorem GroundTailCharts.observations (h : GroundTailCharts w γ δ S L J A D E)
    (hl : preorderOn S L) (hb : belongs b S)
    (hu : embeds U w) (hH : functionOn H w)
    (hx : ∀ x, belongs x X → ∃ n i p v, belongs n w ∧ groundDiagramLabel x n p v ∧
      groundDiagramNode w U S L b B W H J A D E F n i p v) :
    ∃ O, functionGraph O X S ∧
      ∀ x r n p v R π, graphAt O x r → groundDiagramLabel x n p v →
        graphAt D n R → graphAt E n π → groundTailObservation L γ b R π p v r := by
  obtain ⟨O,hO,hobs⟩ := ground_uniformize X observationAtF ![D,E,L,γ,b] (by
    intro x hx'
    obtain ⟨n,i,p,v,hn,htag,P,R,π,Y,hi,hP,hR,hπ,_,M',hp,_,hMS,hMU,hd,hv,_,hr⟩ := hx x hx'
    obtain ⟨K,hK,_⟩ := hH.entry hn
    have c := h.atCut _ _ _ _ _ hi hP hR hπ
    obtain ⟨r,hor⟩ := c.observe p v M' b hp hv hd hMS ((embeds.subset hMU).trans hu) hb (by
      intro a y hay
      obtain ⟨_,_,t,hyt,hdec⟩ := hr K hK a y hay
      exact hl.2.2 _ _ _ hyt hdec.1)
    exact ⟨r,(realize_observationAt _).mpr ⟨n,p,v,R,π,htag,hR,hπ,hor⟩⟩)
  have obs (x r) (hr : graphAt O x r) : ∃ n p v R π, groundDiagramLabel x n p v ∧
      graphAt D n R ∧ graphAt E n π ∧ groundTailObservation L γ b R π p v r :=
    (realize_observationAt _).mp (hobs x r hr)
  refine ⟨O,hO.bounded_by ?_,?_⟩
  · intro x r hr
    obtain ⟨_,_,_,_,_,_,_,_,ho⟩ := obs x r hr
    exact (hl.2.1 _ _ ho.le).1
  · intro x r n p v R π hr ht hR hπ
    obtain ⟨_,_,_,_,_,ht',hR',hπ',ho⟩ := obs x r hr
    obtain ⟨rfl,rfl,rfl⟩ := ht.inj ht'
    obtain rfl := h.orders.single hR hR'
    obtain rfl := h.maps.single hπ hπ'
    exact ho

/-- From the one-step advance and a single initial node to a serial
program with the requested bound on every decision row. -/
theorem GroundTailCharts.program (h : GroundTailCharts w γ δ S L J A D E)
    (hw : omegaSet w) (hl : preorderOn S L) (hb : belongs b S)
    (hist : ∀ x, belongs x S → functionOn x δ)
    (ht : groundDecisionTable L b w B W) (hu : embeds U w) (hH : functionOn H w)
    (hbound : ∀ n K a, graphAt H n K → graphAt f n a → embeds K a)
    (start : ∃ e i p v, isEmptySet e ∧ groundDiagramNode w U S L b B W H J A D E F e i p v)
    (step : groundDiagramTransitions w U S L b B W H J A D E F) :
    ∃ X N C O, GroundTailProgram S L w γ δ X N C O ∧ groundTailRows L w b B W f X N O := by
  obtain ⟨X,N,C,hC,hx,make,tag⟩ := groundDiagramNode.vertices
    (U := U) (S := S) (L := L) (b := b) (B := B) (W := W) (H := H)
    (D := D) (E := E) (F := F) h.cuts h.carriers
  have ch : functionOn C X := ⟨δ,hC⟩
  have jh : functionOn J w := ⟨δ,h.cuts⟩
  obtain ⟨O,hO,obs⟩ := h.observations hl hb hu hH (X := X) (B := B) (W := W) (F := F) (by
    intro x hX
    obtain ⟨n,i,p,v,hn,_,_,ha,hs⟩ := hx x hX
    exact ⟨n,i,p,v,hn,ha,hs⟩)
  have node (n x i : M) (hX : belongs x X) (hnx : graphAt N n x) (hxi : graphAt C x i) :
      ∃ p v, groundDiagramLabel x n p v ∧ groundDiagramNode w U S L b B W H J A D E F n i p v := by
    obtain ⟨m,j,p,v,_,_,hxj,ht',hs⟩ := hx x hX
    obtain ⟨p',v',ht''⟩ := tag n x hnx
    obtain rfl := (ht'.inj ht'').1
    obtain rfl := ch.single hxj hxi
    exact ⟨p,v,ht',hs⟩
  have cut (n x i : M) (hX : belongs x X) (hnx : graphAt N n x) (hxi : graphAt C x i) :
      graphAt J n i := by
    obtain ⟨_,_,_,_,_,_,_,hi,_⟩ := node n x i hX hnx hxi
    exact hi
  refine ⟨X,N,C,O,⟨hC,hO,fun n x i _ hX hnx hxi => h.base _ _ (cut n x i hX hnx hxi),
    ?_,?_,?_⟩,?_⟩
  · intro d hd
    obtain ⟨n,i,hi,hdi⟩ := h.cofinal d hd
    exact ⟨n,jh.domain hi,fun x k hX hnx hxk => jh.single hi (cut n x k hX hnx hxk) ▸ hdi⟩
  · obtain ⟨e,i,p,v,he,hs⟩ := start
    obtain ⟨e',he',hem⟩ := hw.1.1
    obtain rfl := he.unique hem
    obtain ⟨x,hX,hN,_⟩ := make _ _ _ _ he' hs
    exact ⟨_,x,he,hX,hN⟩
  · intro n hn x i r hX hnx hxi hxr m hnm
    obtain ⟨p,v,ht',hs⟩ := node n x i hX hnx hxi
    obtain ⟨j,q,v',τ,hs',hqp,hτ,hc,hlink⟩ := step n i p v hn hs m hnm
    obtain ⟨m',hm,hmm⟩ := hw.1.2 _ hn
    obtain rfl := hmm.unique hnm
    obtain ⟨y,hY,hny,hyj,ht''⟩ := make _ _ _ _ hm hs'
    obtain ⟨s,_,hys,_⟩ := hO.2 _ hY
    obtain ⟨P,R,π,_,hi,hP,hR,hπ,_,U',_,_,_,_,_,hv,_⟩ := hs
    obtain ⟨Q,Z,σ,_,hj,hQ,hZ,hσ,_⟩ := hs'
    have cp := h.atCut _ _ _ _ _ hi hP hR hπ
    have cq := h.atCut _ _ _ _ _ hj hQ hZ hσ
    have hr := obs _ _ _ _ _ _ _ hxr ht' hR hπ
    have hs := obs _ _ _ _ _ _ _ hys ht'' hZ hσ
    refine ⟨y,j,s,hY,hny,hyj,hys,?_⟩
    exact hr.move hs hl cp.order cp.projection cq.projection (hτ _ _ _ _ hQ hZ hP hR)
      cp.restrict (hc _ _ hπ hσ) hqp hv (hlink _ _ hR hZ) (h.strict _ _ _ _ hnm hi hj)
      (hist r (hO.value hX hxr))
  · intro n hn
    refine ⟨n,hn,?_⟩
    intro x r hX hnx hxr
    obtain ⟨i,hi,_⟩ := ch.entry hX
    obtain ⟨p,v,ht',P,R,π,_,hj,hP,hR,hπ,_,U',_,_,_,_,_,_,_,hread⟩ := node n x i hX hnx hi
    obtain ⟨K,hK,_⟩ := hH.entry hn
    have hr := obs _ _ _ _ _ _ _ hxr ht' hR hπ
    exact ⟨hr.le,fun a ha D' hd =>
      hr.width (h.atCut _ _ _ _ _ hj hP hR hπ).projection hl (ht n hn)
        (hread K hK) hd (hbound n K a hK ha)⟩

end Michael.Internal
