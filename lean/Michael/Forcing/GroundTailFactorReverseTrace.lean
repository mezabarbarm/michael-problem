module

public import Michael.Forcing.GroundTailFactorData

/-! # Two-way trace equivalence of the actual factor extensions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}
variable {J : Set (hg.Extension ho.preorder)} {t : hg.Extension ho.preorder}
variable [hg.Extension ho.preorder ⊨ ZFC.theory]

/-- The reverse of GroundFactor.trace. An old set of forcing-membership
tests is evaluated with the quotient generic; conditions accepted by
that generic are exactly the checks of the one-step filter. -/
theorem GroundFactor.trace_reverse (f : GroundFactor hg ho π S L Q Z)
    (hH : GroundGeneric S L H) (hc : forcingOrder S L c)
    (hJ : GroundGeneric Q Z J) (hj : hg.embed ho '' H = J)
    (ht : forcingOrder Q Z t) :
    GroundTailTrace (hH.embed hc) (hJ.embed ht ∘ hg.embed ho) := by
  let _ := hJ.zfc ht
  intro X Y
  obtain ⟨V,rfl⟩ := hH.interpret_surjective hc.preorder Y
  let φ : Code 7 := exQ (checkedNameF 0 2 5 6 ⊓ groundForceMemF 0 1 4 6 3)
  let v : Fin 5 → M := ![S,L,c,V.val,π]
  /- The first appended value is at index 5, followed by the argument
  at 6 and the checked name at 7. Use a four-parameter formula. -/
  let φ' : Code 6 := exQ (checkedNameF 0 2 5 6 ⊓ groundForceMemF 0 1 4 6 3)
  obtain ⟨D,hD⟩ := ground_graph S X φ' ![S,L,c,V.val]
  have hd (z : M) : belongs z D ↔ ∃ s, belongs s S ∧ ∃ x, belongs x X ∧
      (∃ u, checkedName S c x u ∧ groundForceMem S L s u V.val) ∧ pairCode z s x := by
    simp only [hD,φ',exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_checkedName,realize_groundForceMem]
    rfl
  have rel (s x : M) (hs : belongs s S) (hx : belongs x X) :
      graphAt D s x ↔ groundForceMem S L s (hc.check x).val V.val := by
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨s',_,x',_,⟨u,hu,hf⟩,he'⟩ := (hd p).mp hp
      obtain ⟨rfl,rfl⟩ := he.inj he'
      exact hu.unique (hc.checked x) ▸ hf
    · intro hf
      obtain ⟨p,hp⟩ := pairCode_exists s x
      exact ⟨p,(hd p).mpr ⟨s,hs,x,hx,⟨_,hc.checked x,hf⟩,hp⟩,hp⟩
  obtain ⟨K,hK⟩ := hJ.generic_value ht
  let e := hJ.embed ht ∘ hg.embed ho
  obtain ⟨Y,hY⟩ := ground_separate (e X)
    (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![K,e D]
  have hy (u : hJ.Extension ht.preorder) : belongs u Y ↔ belongs u (e X) ∧
      ∃ v, belongs v K ∧ graphAt (e D) v u := by
    simp only [hY,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    rfl
  have hre (s x : M) : graphAt (e D) (e s) (e x) ↔ graphAt D s x :=
    (hJ.embed_graph ht _ _ _).trans (hg.embed_graph ho _ _ _)
  refine ⟨Y,fun u hu => ((hy u).mp hu).1,?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨s,hs,hf⟩ := (hH.interpret_mem hc.preorder (hc.check x) V).mp h
    have hsJ : hg.embed ho s ∈ J := hj ▸
      (show hg.embed ho s ∈ hg.embed ho '' H from ⟨s,hs,rfl⟩)
    exact (hy _).mpr ⟨(hJ.embed_mem ht _ _).mpr ((hg.embed_mem ho x X).mpr hx),
      _,(hK _).mpr ⟨_,hsJ,rfl⟩,(hre s x).mpr ((rel s x (hH.domain hs) hx).mpr hf)⟩
  · intro h
    obtain ⟨_,u,hu,hux⟩ := (hy _).mp h
    obtain ⟨q,hq,rfl⟩ := (hK u).mp hu
    obtain ⟨s,hs,e'⟩ := (show q ∈ hg.embed ho '' H from hj.symm ▸ hq)
    subst q
    exact (hH.interpret_mem hc.preorder (hc.check x) V).mpr
      ⟨s,hs,(rel s x (hH.domain hs) hx).mp ((hre s x).mp hux)⟩

theorem GroundTailTrace.trans {N D E : Type u} [language.Structure N]
    [language.Structure D] [language.Structure E] {a : M → N}
    {b : M → D} {c : M → E} (ha : GroundTailTrace a b)
    (hb : GroundTailTrace b c) : GroundTailTrace a c := by
  intro X Y
  obtain ⟨U,_,hU⟩ := ha X Y
  obtain ⟨V,hV,hVe⟩ := hb X U
  exact ⟨V,hV,fun x hx => (hU x hx).trans (hVe x hx)⟩

end Michael.Internal
