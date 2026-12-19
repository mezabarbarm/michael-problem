module

public import Michael.Forcing.GroundFamilyEvaluation
public import Michael.Forcing.GroundRealTrace

/-! # Graphs obtained by pairing two internal families of values -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundValueGraph (f g w T : M) : Prop :=
  ∀ u, belongs u T ↔ ∃ a x y, graphAt f a x ∧ graphAt g a y ∧
    functionGraph x w w ∧ pairCode u x y

def groundValueGraphF (f g w T : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc
  let u := (Fin.last n).castSucc.castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc
  let y := Fin.last (n+3)
  allQ (iffQ (belongsF (Fin.last n) T.castSucc)
    (exQ (exQ (exQ (graphAtF (l f) a x ⊓ (graphAtF (l g) a y ⊓
      (functionGraphF x (l w) (l w) ⊓ pairCodeF u x y)))))))

theorem realize_groundValueGraph (f g w T : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundValueGraphF f g w T).Realize e v ↔
      groundValueGraph (v f) (v g) (v w) (v T) := by
  simp only [groundValueGraphF,groundValueGraph,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_functionGraph,
    realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

def groundValueGraphName (P R t w f g z : M) : Prop :=
  groundName P z ∧ ∃ k, checkedName P t w k ∧
    groundForces P R (groundValueGraphF (0 : Fin 4) 1 2 3) t ![f,g,k,z]

def groundValueGraphNameF (P R t w f g z : Fin n) : Code n :=
  groundNameF P z ⊓ exQ (checkedNameF P.castSucc t.castSucc w.castSucc (Fin.last n) ⊓
    groundForcesF (groundValueGraphF (0 : Fin 4) 1 2 3)
      P.castSucc R.castSucc t.castSucc ![f.castSucc,g.castSucc,Fin.last n,z.castSucc])

theorem realize_groundValueGraphName (P R t w f g z : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundValueGraphNameF P R t w f g z).Realize e v ↔
      groundValueGraphName (v P) (v R) (v t) (v w) (v f) (v g) (v z) := by
  have he (k : M) : Fin.snoc v k ∘ ![f.castSucc,g.castSucc,Fin.last n,z.castSucc] =
      ![v f,v g,k,v z] := by
    funext i; fin_cases i <;> simp [Function.comp_def]
  simp only [groundValueGraphNameF,groundValueGraphName,exQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_ex,realize_groundName,
    realize_checkedName,realize_groundForces,Fin.snoc_last,Fin.snoc_castSucc,he]

variable [M ⊨ ZFC.theory] {f g w T A B P R t : M}

theorem ground_value_graph (hf : functionOn f A) (hg : functionOn g B) (w : M) :
    ∃ T, groundValueGraph f g w T := by
  obtain ⟨X,hX,_⟩ := hf.range
  obtain ⟨Y,hY,_⟩ := hg.range
  obtain ⟨T,hT⟩ := ground_graph X Y
    (exQ (graphAtF 0 5 3 ⊓ (graphAtF 1 5 4 ⊓ functionGraphF 3 2 2))) ![f,g,w]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_functionGraph] at hT
  refine ⟨T,fun u => (hT u).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,_,y,_,⟨a,hax,hay,hx⟩,hpair⟩
    exact ⟨a,x,y,hax,hay,hx,hpair⟩
  · rintro ⟨a,x,y,hax,hay,hx,hpair⟩
    exact ⟨x,(hX x).mpr ⟨a,hax⟩,y,(hY y).mpr ⟨a,hay⟩,⟨a,hax,hay,hx⟩,hpair⟩

theorem groundValueGraph.at_iff (h : groundValueGraph f g w T) (x y : M) :
    graphAt T x y ↔ functionGraph x w w ∧ ∃ a, graphAt f a x ∧ graphAt g a y := by
  constructor
  · rintro ⟨u,hu,hpair⟩
    obtain ⟨a,x',y',hax,hay,hx,hpair'⟩ := (h u).mp hu
    obtain ⟨ex,ey⟩ := hpair'.inj hpair
    subst x'; subst y'
    exact ⟨hx,a,hax,hay⟩
  · rintro ⟨hx,a,hax,hay⟩
    obtain ⟨u,hu⟩ := pairCode_exists x y
    exact ⟨u,(h u).mpr ⟨a,x,y,hax,hay,hx,hu⟩,hu⟩

theorem groundValueGraphName.interpret (h : groundValueGraphName P R t w f g T)
    (ho : forcingOrder P R t) (hf : groundName P f) (hg : groundName P g)
    {G : Set M} (hG : GroundGeneric P R G) :
    groundValueGraph (hG.interpret ho.preorder ⟨f,hf⟩) (hG.interpret ho.preorder ⟨g,hg⟩)
      (hG.embed ho w) (hG.interpret ho.preorder ⟨T,h.1⟩) := by
  obtain ⟨k,hk,ht⟩ := h.2
  have ek : k = (ho.check w).val := hk.unique (ho.checked w)
  subst k
  let v : Fin 4 → GroundName P := ![⟨f,hf⟩,⟨g,hg⟩,ho.check w,⟨T,h.1⟩]
  have he : Subtype.val ∘ v = ![f,g,(ho.check w).val,T] := by
    funext i; fin_cases i <;> rfl
  have e := (hG.truth ho.preorder (groundValueGraphF (0 : Fin 4) 1 2 3) v).mpr
    ⟨t,hG.top_mem ho,by rw [he]; exact ht⟩
  exact (realize_groundValueGraph _ _ _ _ _ _).mp e

theorem forcingOrder.value_graph_name [Countable M] (ho : forcingOrder P R t)
    {Y N O a b : M} (ha : groundFamilyEvaluation P R t Y N a)
    (hb : groundFamilyEvaluation P R t Y O b) (w : M) :
    ∃ z, groundValueGraphName P R t w a b z := by
  let v : Fin 3 → GroundName P := ![⟨a,ha.2.2.1⟩,⟨b,hb.2.2.1⟩,ho.check w]
  let φ : Code 4 := groundValueGraphF 0 1 2 3
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 φ v (by
    intro G hg _
    let _ := hg.zfc ho
    obtain ⟨T,hT⟩ := ground_value_graph (ha.function ho hg) (hb.function ho hg) (hg.embed ho w)
    exact ⟨T,(realize_groundValueGraph _ _ _ _ _ _).mpr hT⟩)
  refine ⟨z.val,z.property,(ho.check w).val,ho.checked w,?_⟩
  let v' : Fin 4 → GroundName P := Fin.snoc v z
  have he : Subtype.val ∘ v' = ![a,b,(ho.check w).val,z.val] := by
    funext i; fin_cases i <;> rfl
  rw [← he]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v').mpr
  intro G hg _
  change φ.Realize default (hg.interpret ho.preorder ∘ v')
  rw [show v' = Fin.snoc v z from rfl,Fin.comp_snoc]
  exact hz G hg (hg.top_mem ho)

end Michael.Internal
