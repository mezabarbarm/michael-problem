module

public import Michael.Ultra.GroundTreeReadings

/-!
# Thinning the immediate successors at each node

At the positive index k assigned to a node, the surviving successors
use at most g(i) digits in coordinate i. If g(i) ≤ k their digit is
the parent's digit.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w L P R T B W i v s t H J h A V g f k : M}

def groundTreeEdges (Ω U T V g t k H : M) : Prop :=
  isSubset H T ∧ groundUltraSplit Ω U H t ∧ ∀ i a, graphAt g i a →
    ∃ X, embeds X a ∧ ∀ d, groundColorOccurs V H i d →
      belongs d X ∧ (¬ belongs k a → groundSequenceDigit V t i d)

def groundTreeEdgesF (Ω U T V g t k H : Fin n) : Code n :=
  let z := fun {m : ℕ} (x : Fin m) => x.castSucc.castSucc
  let l := fun x : Fin n => z (z x)
  let i := (Fin.last n).castSucc
  let a := Fin.last (n+1)
  let X := Fin.last (n+2)
  let d := Fin.last (n+3)
  isSubsetF H T ⊓ (groundUltraSplitF Ω U H t ⊓
    allQ (allQ (impQ (graphAtF (z g) i a) (exQ (embedsF X a.castSucc ⊓
      allQ (impQ (groundColorOccursF (l V) (l H) (z i) d)
        (belongsF d X.castSucc ⊓ impQ (notQ (belongsF (l k) (z a)))
          (groundSequenceDigitF (l V) (l t) (z i) d))))))))

theorem realize_groundTreeEdges (Ω U T V g t k H : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundTreeEdgesF Ω U T V g t k H).Realize e z ↔
      groundTreeEdges (z Ω) (z U) (z T) (z V) (z g) (z t) (z k) (z H) := by
  simp only [groundTreeEdgesF,groundTreeEdges,allQ,impQ,exQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_isSubset,realize_groundUltraSplit,realize_graphAt,
    realize_embeds,realize_groundColorOccurs,realize_belongs,realize_groundSequenceDigit,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_children_colors (Ω : M) (hv : functionOn V T)
    (hvec : ∀ t v, graphAt V t v → groundColorVector w h v)
    (ht : graphAt V t v) :
    ∃ c, functionOn c Ω ∧ (∀ e x, graphAt c e x → groundColorVector w h x) ∧
      ∀ e, belongs e Ω → ∀ u, groundUltraNext Ω t e u → belongs u T →
        ∀ x, graphAt V u x → graphAt c e x := by
  let φ : Code 8 := groundColorVectorF 0 1 7 ⊓ allQ (impQ (groundUltraNextF 2 3 6 8)
    (impQ (belongsF 8 4) (graphAtF 5 8 7)))
  obtain ⟨c,hc,hc'⟩ := ground_uniformize Ω φ ![w,h,Ω,t,T,V] (by
    intro e _
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_groundColorVector,realize_groundUltraNext,realize_belongs,
      realize_graphAt]
    by_cases hs : ∃ u, groundUltraNext Ω t e u ∧ belongs u T
    · obtain ⟨u,hn,hu⟩ := hs
      obtain ⟨x,hx,_⟩ := hv.entry hu
      exact ⟨x,hvec u x hx,fun z hz _ => hn.unique hz ▸ hx⟩
    exact ⟨v,hvec t v ht,fun u hn hu => (hs ⟨u,hn,hu⟩).elim⟩)
  have read (e x : M) (he : graphAt c e x) : groundColorVector w h x ∧
      ∀ u, groundUltraNext Ω t e u → belongs u T → graphAt V u x := by
    have h := hc' e x he
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_groundColorVector,realize_groundUltraNext,realize_belongs,
      realize_graphAt] at h
    exact h
  refine ⟨c,hc,fun e x h => (read e x h).1,?_⟩
  intro e he u hn hu x hx
  obtain ⟨z,hz,_⟩ := hc.entry he
  exact hv.single ((read e z hz).2 u hn hu) hx ▸ hz

theorem groundUltraTree.edges (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hcol : groundUltraColors Ω w U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionTable R T w B W) (hJ : functionOn J A) (hh : functionGraph h w w)
    (hv : functionOn V T) (hvec : ∀ t v, graphAt V t v → groundTreeReading w Ω U R T B W J h t v)
    (hg : groundWidth w g) (ht : belongs t T) (hk : belongs k w) :
    ∃ H, groundTreeEdges Ω U T V g t k H := by
  obtain ⟨v,hvt,_⟩ := hv.entry ht
  obtain ⟨c,hc,hc',hnext⟩ := ground_children_colors Ω hv (fun t v h => (hvec t v h).1) hvt
  obtain ⟨D,x,hD,hx,hthin⟩ := hcol c h g ⟨hh,hc,hc',hg⟩
  have hcl (i a : M) (hia : graphAt v i a) : groundClusterDigit c U i a := by
    obtain ⟨E,he,he'⟩ := (hvec t v hvt).stable hT ht hw hu hp hr hd hJ hv hvec hia
    refine ⟨E,he,fun e h => ?_⟩
    obtain ⟨u,hn,y,hy,ha⟩ := he' e h
    exact ⟨y,hnext e (hu.typed E he e h) u hn (hv.domain hy) y hy,ha⟩
  obtain ⟨m,hm,hcut⟩ := hg.small_prefix hw hk
  obtain ⟨E,hE,hagree⟩ := hu.cluster_prefix hw hc (fun e x h => (hc' e x h).1)
    (hvec t v hvt).1.1 hcl hm
  obtain ⟨F,hF,hf⟩ := hu.intersection D E hD hE
  obtain ⟨H,hH⟩ := ground_separate T (exQ
    (belongsF 4 0 ⊓ groundUltraNextF 1 2 4 3)) ![F,Ω,t]
  have hhe (u : M) : belongs u H ↔ belongs u T ∧ ∃ e, belongs e F ∧ groundUltraNext Ω t e u := by
    simp only [hH,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundUltraNext]
    rfl
  refine ⟨H,fun u h => ((hhe u).mp h).1,?_,?_⟩
  · obtain ⟨G,hG,hG'⟩ := (hT.2 t ht).2.2.2
    obtain ⟨Y,hY,hy⟩ := hu.intersection G F hG hF
    refine ⟨Y,hY,fun e he => ?_⟩
    obtain ⟨heg,hef⟩ := (hy e).mp he
    obtain ⟨u,hn,hut⟩ := hG' e heg
    exact ⟨u,hn,(hhe u).mpr ⟨hut,e,hef,hn⟩⟩
  · intro i a hia
    have hi := (show functionOn g w from ⟨w,hg.1⟩).domain hia
    obtain ⟨b,_,hib,_⟩ := hx.1.2 i hi
    obtain ⟨X,hX,_,hocc⟩ := hthin i a b hia hib
    refine ⟨X,hX,?_⟩
    rintro d ⟨u,hu',z,hz,hid⟩
    obtain ⟨hut,e,hef,hn⟩ := (hhe u).mp hu'
    obtain ⟨hed,hee⟩ := (hf e).mp hef
    have hez := hnext e (hu.typed F hF e hef) u hn hut z hz
    exact ⟨hocc d ⟨e,hed,z,hez,hid⟩,
      fun hka => ⟨v,hvt,(hagree e hee z hez i (hcut i a hia hka) d).mpr hid⟩⟩

end Michael.Internal
