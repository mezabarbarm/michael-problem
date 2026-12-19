module

public import Michael.Model.GroundMichaelAssemblyTree
public import Michael.Forcing.GroundTailPresentationCopy
public import Michael.Forcing.GroundTailFactorTransfer

/-! # A tail can be taken after the selected component

The membership relation of a name, on checked arguments and checked
conditions, is a single internal graph. Transfer that graph before
evaluating it in the corresponding tail filter. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M N D : Type u} [language.Structure M] [language.Structure N] [language.Structure D]
  [M ⊨ ZFC.theory] [N ⊨ ZFC.theory] [D ⊨ ZFC.theory]
  {e : M → N} {a : M → D} {w S L t : M}
  {act : M → Prop} {Q Z : N} {Q' Z' : D} {H : Set M}

theorem GroundTailPresentation.post_trace (p : GroundTailPresentation e S L act Q Z)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w) (tr : GroundTailTrace e a)
    (ho : forcingOrder Q Z (e t)) (hg : GroundGeneric Q Z (e '' H))
    (ho' : forcingOrder Q' Z' (a t)) (hg' : GroundGeneric Q' Z' (a '' H)) :
    GroundTailTrace (hg.embed ho ∘ e) (hg'.embed ho' ∘ a) := by
  let _ := hg'.zfc ho'
  intro X Y
  obtain ⟨V,rfl⟩ := hg.interpret_surjective ho.preorder Y
  let φ : Code 6 := exQ (checkedNameF 0 2 5 6 ⊓ groundForceMemF 0 1 4 6 3)
  obtain ⟨U,hU⟩ := ground_graph Q (e X) φ ![Q,Z,e t,V.val]
  have hd (z : N) : belongs z U ↔ ∃ s, belongs s Q ∧ ∃ x, belongs x (e X) ∧
      (∃ u, checkedName Q (e t) x u ∧ groundForceMem Q Z s u V.val) ∧ pairCode z s x := by
    simp only [hU,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_checkedName,realize_groundForceMem]
    rfl
  have rel (s x : N) (hs : belongs s Q) (hx : belongs x (e X)) :
      graphAt U s x ↔ groundForceMem Q Z s (ho.check x).val V.val := by
    constructor
    · rintro ⟨r,hr,he⟩
      obtain ⟨s',_,x',_,⟨u,hu,hf⟩,he'⟩ := (hd r).mp hr
      obtain ⟨rfl,rfl⟩ := he.inj he'
      exact hu.unique (ho.checked x) ▸ hf
    · intro hf
      obtain ⟨r,hr⟩ := pairCode_exists s x
      exact ⟨r,(hd r).mpr ⟨s,hs,x,hx,⟨_,ho.checked x,hf⟩,hr⟩,hr⟩
  obtain ⟨U',_,he⟩ := tr.graph c k S X U
  obtain ⟨K,hK⟩ := hg'.generic_value ho'
  obtain ⟨Y,hY⟩ := ground_separate (hg'.embed ho' (a X))
    (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![K,hg'.embed ho' U']
  have hy (u : hg'.Extension ho'.preorder) : belongs u Y ↔ belongs u (hg'.embed ho' (a X)) ∧
      ∃ v, belongs v K ∧ graphAt (hg'.embed ho' U') v u := by
    simp only [hY,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    rfl
  refine ⟨Y,fun u hu => ((hy u).mp hu).1,?_⟩
  intro x hx
  have hr (s : M) (hs : s ∈ H) :
      graphAt (hg'.embed ho' U') (hg'.embed ho' (a s)) (hg'.embed ho' (a x)) ↔
        groundForceMem Q Z (e s) (ho.check (e x)).val V.val := by
    have hsQ := hg.domain (show e s ∈ e '' H from ⟨s,hs,rfl⟩)
    exact (hg'.embed_graph ho' _ _ _).trans
      ((he s (p.sub s ((p.mem c s).mp hsQ)) x hx).symm.trans
      (rel _ _ hsQ ((c.mem _ _).mpr hx)))
  constructor
  · intro h
    obtain ⟨_,⟨s,hs,rfl⟩,hf⟩ := (hg.interpret_mem ho.preorder (ho.check (e x)) V).mp h
    exact (hy _).mpr ⟨(hg'.embed_mem ho' _ _).mpr ((k.mem _ _).mpr hx),
      _,(hK _).mpr ⟨_,⟨s,hs,rfl⟩,rfl⟩,(hr s hs).mpr hf⟩
  · intro h
    obtain ⟨_,u,hu,hux⟩ := (hy _).mp h
    obtain ⟨_,⟨s,hs,rfl⟩,rfl⟩ := (hK u).mp hu
    exact (hg.interpret_mem ho.preorder (ho.check (e x)) V).mpr
      ⟨_,⟨s,hs,rfl⟩,(hr s hs).mp hux⟩

variable {P R b π : M} {G : Set M}

theorem GroundProjection.actual_ultra_tail
    (pr : GroundProjection π P R S L) (onto : surjectiveGraph π P S)
    (ho : forcingOrder P R t) (hs : forcingOrder S L b)
    (hg : GroundGeneric P R G) (hw : omegaSet w)
    (hl : (hg.project ho.preorder pr).hasFactorLaver hs π P R w)
    (k : GroundTailCheck a w)
    (tr : GroundTailTrace ((hg.project ho.preorder pr).embed hs) a)
    (back : GroundTailTrace a ((hg.project ho.preorder pr).embed hs)) :
    ∃ Q' Z', ∃ ho' : forcingOrder Q' Z' (a t), ∃ hg' : GroundGeneric Q' Z' (a '' G),
      groundLaver Q' Z' (a w) ∧
      GroundTailTrace (hg'.embed ho' ∘ a) (hg.embed ho) ∧
      GroundTailTrace (hg.embed ho) (hg'.embed ho' ∘ a) := by
  let hq := hg.project ho.preorder pr
  let _ := hq.zfc hs
  let c := hq.tail_check hs hw
  obtain ⟨Q,Z,f,hL⟩ := hl
  let g := f.to_quotient hg (fun s hs p hp => ⟨s,hs,hp⟩)
  let o := f.forcing ho (fun p hp => by
    obtain ⟨s,_,hsp⟩ := onto.2 p hp
    exact ⟨s,hsp⟩)
  obtain ⟨Q',Z',q,o',g'⟩ := f.presentation.copy c k tr back o g
  exact ⟨Q',Z',o',g',back.transfer k c q f.presentation hL,
    (q.post_trace k c back o' g' o g).trans (f.trace hg ho rfl g rfl o),
    (f.trace_reverse hg ho g rfl o).trans (f.presentation.post_trace c k tr o g o' g')⟩

end Michael.Internal
