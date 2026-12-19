module

public import Michael.Forcing.GroundTailFactor
public import Michael.Forcing.GroundSetTrace

/-!
# From a two-step extension to a single extension, on arbitrary old carriers

Given Gi and J = Gj/Gi, encode a subset of an old set X by
{(s,x) ∈ Pj × X : check s forces check x into its J-name}.
This code lives in M[Gi]. Lift it to M[Gj] and evaluate it using Gj.
No external recursion on names or well-foundedness of M is assumed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T U τ σ w : M} {A B ρ : hg.Extension ho.preorder}


def GroundTailTrace {N D : Type u} [language.Structure N] [language.Structure D]
    (e : M → N) (a : M → D) : Prop :=
  ∀ X Y, ∃ V, isSubset V (a X) ∧ ∀ x, belongs x X → (belongs (e x) Y ↔ belongs (a x) V)

variable {J : Set (hg.Extension ho.preorder)} {t : hg.Extension ho.preorder}
variable [hg.Extension ho.preorder ⊨ ZFC.theory]

theorem GroundFactor.trace (f : GroundFactor hg ho π S L Q Z)
    (hH : GroundGeneric S L H) (hc : forcingOrder S L c)
    (hG : {p | ∃ s ∈ H, graphAt π s p} = G) (hJ : GroundGeneric Q Z J)
    (hj : hg.embed ho '' H = J) (ht : forcingOrder Q Z t) :
    GroundTailTrace (hJ.embed ht ∘ hg.embed ho) (hH.embed hc) := by
  subst G
  subst J
  let _ := hH.zfc hc
  intro X Y
  obtain ⟨y,rfl⟩ := hJ.interpret_surjective ht.preorder Y
  obtain ⟨D,hD,_⟩ := ground_product S X
  obtain ⟨U,hU⟩ := ground_graph (hg.embed ho S) (hg.embed ho X)
    (exQ (checkedNameF 0 2 5 6 ⊓ groundForceMemF 0 1 4 6 3)) ![Q,Z,t,y.val]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_checkedName,
    realize_groundForceMem] at hU
  change ∀ z, belongs z U ↔ ∃ s, belongs s (hg.embed ho S) ∧
    ∃ x, belongs x (hg.embed ho X) ∧
      (∃ v, checkedName Q t x v ∧ groundForceMem Q Z s v y.val) ∧ pairCode z s x at hU
  have sub : isSubset U (hg.embed ho D) := by
    intro z hz
    obtain ⟨s,hs,x,hx,_,he⟩ := (hU z).mp hz
    exact (hg.embed_product ho hD z).mpr ⟨s,hs,x,hx,he⟩
  obtain ⟨V,hV,_⟩ := f.projection.lift_subset hc ho hH sub
  have rel (s x : M) (hs : belongs s S) (hx : belongs x X) :
      graphAt V (hH.embed hc s) (hH.embed hc x) ↔
        groundForceMem Q Z (hg.embed ho s) (ht.check (hg.embed ho x)).val y.val := by
    obtain ⟨z,hz⟩ := pairCode_exists s x
    rw [graphAt_iff ((hH.embed_pair hc z s x).mpr hz),
      ← hV.2.2 z ((hD z).mpr ⟨s,hs,x,hx,hz⟩)]
    have he := (hg.embed_pair ho z s x).mpr hz
    constructor
    · intro hz'
      obtain ⟨s',_,x',_,⟨v,hv,hm⟩,hp⟩ := (hU _).mp hz'
      obtain ⟨rfl,rfl⟩ := hp.inj he
      exact (hv.unique (ht.checked _)) ▸ hm
    · intro hm
      exact (hU _).mpr ⟨_,(hg.embed_mem ho s S).mpr hs,_,(hg.embed_mem ho x X).mpr hx,
        ⟨_,ht.checked _,hm⟩,he⟩
  obtain ⟨F,hF⟩ := hH.generic_value hc
  obtain ⟨W,hW⟩ := ground_separate (hH.embed hc X)
    (exQ (belongsF 3 0 ⊓ graphAtF 1 3 2)) ![F,V]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_graphAt] at hW
  change ∀ u, belongs u W ↔ belongs u (hH.embed hc X) ∧ ∃ q, belongs q F ∧ graphAt V q u at hW
  refine ⟨W,fun _ h => ((hW _).mp h).1,?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨_,⟨s,hs,rfl⟩,hm⟩ := (hJ.interpret_mem ht.preorder (ht.check (hg.embed ho x)) y).mp h
    exact (hW _).mpr ⟨(hH.embed_mem hc _ _).mpr hx,_,
      (hF _).mpr ⟨s,hs,rfl⟩,(rel s x (hH.domain hs) hx).mpr hm⟩
  · intro h
    obtain ⟨_,q,hq,hv⟩ := (hW _).mp h
    obtain ⟨s,hs,rfl⟩ := (hF q).mp hq
    exact (hJ.interpret_mem ht.preorder (ht.check (hg.embed ho x)) y).mpr
      ⟨_,⟨s,hs,rfl⟩,(rel s x (hH.domain hs) hx).mp hv⟩

end Michael.Internal
