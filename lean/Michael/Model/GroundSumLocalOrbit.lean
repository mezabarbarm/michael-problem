module

public import Michael.Model.GroundSumLocalStates
public import Michael.Forcing.GroundRelativeLaverPredensityDense

/-! # The internal clock for a tagged extension

All earlier target cuts in U are assumed to admit their interval
extensions. No properness or master at the current limit γ is assumed.
A single internally chosen transition function on ω × X is run in
the ground; its orbit may have nonstandard length.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L i j p q V Z A D B x y X g : M}

namespace groundLocalMasterSystem
variable (hm : groundLocalMasterSystem T C w κ K U)
  (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U)
  (hl : ∀ k, ¬isSuccessor k γ) (hS : groundLayer T C w γ S L)
  (ih : ∀ j, belongs j γ → belongs j U → groundLocalIntervalTo T C w U j)
include hm hγ hγκ hl

include hγu hS ih

theorem move (hx : groundLocalMasterState T C w U γ S L x) (hd : belongs D U) :
    ∃ y, groundLocalMasterState T C w U γ S L y ∧ groundMasterMove T γ S L D x y := by
  obtain ⟨i,p,V,ht,hi,hiu,hs⟩ := hx
  obtain ⟨j,hj,hju,hij,hDj⟩ := hm.nextCut hγ hγκ hl hi hiu hd
  have hij' := (hγ.member hj).1 i hij
  have hc := ih j hj hju i (hγ.member hi) hij' hiu
  have test : ∃ E, belongs E U ∧ groundDense S L E ∧ (groundDense S L D → isSubset E D) := by
    by_cases he : groundDense S L D
    · exact ⟨D,hd,he,fun _ _ e => e⟩
    · exact ⟨S,hm.stages _ hγ hγκ hγu S hS.1,
        ⟨fun _ e => e,fun a ha => ⟨a,ha,(hm.order hγ hγκ hS).1 _ ha⟩⟩,fun e => (he e).elim⟩
  obtain ⟨E,he,hE,hED⟩ := test
  obtain ⟨q,Z,hq,hr,hZ,hlink⟩ := hm.step_dense hγ hγκ hγu hS hi hiu hj hju hij' hs hc he hE
  obtain ⟨a,ha⟩ := pairCode_exists q Z
  obtain ⟨y,hy⟩ := pairCode_exists j a
  have ht' : groundMasterTriple y j q Z := ⟨a,hy,ha⟩
  exact ⟨y,⟨j,q,Z,ht',hj,hju,hq⟩,i,p,V,j,q,Z,ht,ht',hij,hr.2,hDj,
    fun hd' a b hab => hED hd' _ (hZ a b hab),hlink⟩

theorem run (hx : groundLocalMasterState T C w U γ S L x) :
    ∃ g f, functionOn g w ∧ surjectiveGraph f w U ∧
      (∀ e, isEmptySet e → graphAt g e x) ∧
      (∀ n a, graphAt g n a → groundLocalMasterState T C w U γ S L a) ∧
      ∀ n m a b D, isSuccessor n m → graphAt g n a → graphAt g m b → graphAt f n D →
        groundMasterMove T γ S L D a b := by
  obtain ⟨X,hX⟩ := hm.localStateSpace hγ hγκ hS
  obtain ⟨f,hf⟩ := hm.small.surjection hγu
  obtain ⟨H,hH,_⟩ := ground_product w X
  let φ : Code 8 := belongsF 7 0 ⊓ exQ (exQ (exQ
    (pairCodeF 6 8 9 ⊓ (graphAtF 1 8 10 ⊓ groundMasterMoveF 2 3 4 5 10 9 7))))
  let v : Fin 6 → M := ![X,f,T,γ,S,L]
  have eq (d b : M) : φ.Realize default (Fin.snoc (Fin.snoc v d) b) ↔
      belongs b X ∧ ∃ n a D, pairCode d n a ∧ graphAt f n D ∧ groundMasterMove T γ S L D a b := by
    simp only [φ,v,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_pairCode,realize_graphAt,realize_groundMasterMove]
    rfl
  obtain ⟨F,hF,hsel⟩ := ground_uniformize H φ v (by
    intro d hd
    obtain ⟨n,hn,a,ha,hna⟩ := (hH d).mp hd
    obtain ⟨D,hD,hfD,_⟩ := hf.1.2 n hn
    obtain ⟨b,hb,hmv⟩ := hm.move hγ hγκ hγu hl hS ih ((hX a).mp ha) hD
    exact ⟨b,(eq d b).mpr ⟨(hX b).mpr hb,n,a,D,hna,hfD,hmv⟩⟩)
  simp only [eq] at hsel
  obtain ⟨g,hg,h0,hs⟩ := ground_clock_orbit hm.omega hH ((hX _).mpr hx)
    (hF.bounded_by (fun d b hdb => (hsel d b hdb).1))
  have gon : functionOn g w := ⟨X,hg⟩
  refine ⟨g,f,gon,hf,h0,fun n a e => (hX a).mp (hg.value (gon.domain e) e),?_⟩
  intro n m a b D hnm ha hb hD
  obtain ⟨d,hd,hdb⟩ := hs n m a b hnm ha hb
  obtain ⟨_,n',a',D',hd',hD',he⟩ := hsel d b hdb
  obtain ⟨rfl,rfl⟩ := hd.inj hd'
  obtain rfl := hf.1.single (gon.domain ha) hD hD'
  exact he

end groundLocalMasterSystem

private theorem master_split (hg : functionOn g w)
    (he : ∀ n x, graphAt g n x → ∃ i p, pairCode x i p) :
    ∃ J P, functionOn J w ∧ functionOn P w ∧
      ∀ n x i p, graphAt g n x → graphAt J n i → graphAt P n p → pairCode x i p := by
  obtain ⟨J,hJ,ej⟩ := ground_uniformize w (exQ (exQ (graphAtF 0 1 3 ⊓ pairCodeF 3 2 4))) ![g] (by
    intro n hn
    obtain ⟨x,hx,_⟩ := hg.entry hn
    obtain ⟨i,p,hp⟩ := he n x hx
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode]
    exact ⟨i,x,p,hx,hp⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode] at ej
  have e : ∀ n i, graphAt J n i → ∃ x p, graphAt g n x ∧ pairCode x i p := ej
  obtain ⟨P,hP,ep⟩ := ground_uniformize w (exQ (exQ (graphAtF 0 2 4 ⊓
    (graphAtF 1 2 5 ⊓ pairCodeF 4 5 3)))) ![g,J] (by
    intro n hn
    obtain ⟨i,hi,_⟩ := hJ.entry hn
    obtain ⟨x,p,hx,hp⟩ := e n i hi
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode]
    exact ⟨p,x,i,hx,hi,hp⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode] at ep
  refine ⟨J,P,hJ,hP,?_⟩
  intro n x i p hx hi hp
  obtain ⟨x',i',hx',hi',he'⟩ := ep n p hp
  obtain rfl := hg.single hx hx'
  obtain rfl := hJ.single hi hi'
  exact he'

theorem groundLocalMasterState.decode (hg : functionOn g w)
    (h : ∀ n x, graphAt g n x → groundLocalMasterState T C w U γ S L x) :
    ∃ J P F, functionOn J w ∧ functionOn P w ∧ functionOn F w ∧
      ∀ n x i p v, graphAt g n x → graphAt J n i → graphAt P n p → graphAt F n v →
        groundMasterTriple x i p v := by
  obtain ⟨J,Y,hJ,hY,e⟩ := master_split hg (by
    intro n x hx
    obtain ⟨i,_,_,⟨a,ha,_⟩,_⟩ := h n x hx
    exact ⟨i,a,ha⟩)
  obtain ⟨P,F,hP,hF,e'⟩ := master_split hY (by
    intro n a ha
    obtain ⟨x,hx,_⟩ := hg.entry (hY.domain ha)
    obtain ⟨i,hi,_⟩ := hJ.entry (hY.domain ha)
    obtain ⟨i',p,v,⟨a',ha',hp⟩,_⟩ := h n x hx
    obtain ⟨rfl,rfl⟩ := (e n x i a hx hi ha).inj ha'
    exact ⟨p,v,hp⟩)
  refine ⟨J,P,F,hJ,hP,hF,?_⟩
  intro n x i p v hx hi hp hv
  obtain ⟨a,ha,_⟩ := hY.entry (hg.domain hx)
  exact ⟨a,e n x i a hx hi ha,e' n a p v ha hp hv⟩

end Michael.Internal

