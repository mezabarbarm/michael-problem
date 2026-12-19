module

public import Michael.Forcing.GroundActiveGraph
public import Michael.Forcing.GroundBitNames

/-! # A name for the simultaneous evaluation of an internal family of names -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t X A : M}

theorem forcingOrder.name_family (ho : forcingOrder P R t) (hA : functionOn A X)
    (hn : ∀ x y, graphAt A x y → groundName P y) :
    ∃ f : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G),
      functionOn (hg.interpret ho.preorder f) (hg.embed ho X) ∧
      ∀ a y, graphAt (hg.interpret ho.preorder f) a y ↔
        ∃ i, belongs i X ∧ a = hg.embed ho i ∧ ∃ z : GroundName P,
          graphAt A i z.val ∧ y = hg.interpret ho.preorder z := by
  obtain ⟨π,hπ,heπ⟩ := ground_definable_function X P (sameF 2 0) ![t]
    (fun _ p => p = t) (by intro _ _; simp only [realize_same]; rfl)
    (fun _ _ => ⟨t,rfl,fun _ h => h⟩)
    (fun _ _ p hp => hp.symm ▸ ho.2.2.2.1)
  obtain ⟨f,hrel,hf⟩ := ho.active_graph_entries hπ hA hn
  refine ⟨f,?_⟩
  intro G hg
  let _ := hg.zfc ho
  have he (a y : hg.Extension ho.preorder) :
      graphAt (hg.interpret ho.preorder f) a y ↔
        ∃ i, belongs i X ∧ a = hg.embed ho i ∧ ∃ z : GroundName P,
          graphAt A i z.val ∧ y = hg.interpret ho.preorder z := by
    rw [hf G hg a y]
    constructor
    · rintro ⟨i,p,hip,_,ha,z,hz,hy⟩
      exact ⟨i,(show functionOn π X from ⟨P,hπ⟩).domain hip,ha,z,hz,hy⟩
    · rintro ⟨i,hi,ha,z,hz,hy⟩
      exact ⟨i,t,(heπ i hi t).mpr rfl,hg.top_mem ho,ha,z,hz,hy⟩
  refine ⟨?_,he⟩
  obtain ⟨Y,F,hF,hFe⟩ := ground_function (hg.embed ho X)
    (graphAtF 0 1 2) ![hg.interpret ho.preorder f] (by
      intro a ha
      simp only [realize_graphAt]
      obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho a X).mp ha
      obtain ⟨z,hz,_⟩ := hA.entry hi
      let z' : GroundName P := ⟨z,hn i z hz⟩
      refine ⟨hg.interpret ho.preorder z',(he _ _).mpr ⟨i,hi,rfl,z',hz,rfl⟩,?_⟩
      intro y hy
      obtain ⟨j,_,hij,u,hu,hyu⟩ := (he _ y).mp hy
      have hji : j = i := (hg.embed_injective ho hij).symm
      subst j
      have huz : u = z' := Subtype.ext (hA.single hu hz)
      exact hyu.trans (congrArg (hg.interpret ho.preorder) huz))
  simp only [realize_graphAt] at hFe
  have hEq : F = hg.interpret ho.preorder f := by
    apply extensionality
    intro d
    constructor
    · intro hd
      obtain ⟨x,hx,y,_,hpair⟩ := hF.1.1 d hd
      have hxy := (hFe x hx y).mp (show graphAt F x y from ⟨d,hd,hpair⟩)
      exact (Michael.Internal.graphAt_iff hpair _).mp hxy
    · intro hd
      obtain ⟨x,y,hpair⟩ := hrel G hg d hd
      have hxy : graphAt (hg.interpret ho.preorder f) x y := ⟨d,hd,hpair⟩
      obtain ⟨i,hi,hxi,_⟩ := (he x y).mp hxy
      have hx : belongs x (hg.embed ho X) := hxi.symm ▸ (hg.embed_mem ho i X).mpr hi
      exact (Michael.Internal.graphAt_iff hpair F).mp ((hFe x hx y).mpr hxy)
  exact hEq ▸ (show functionOn F (hg.embed ho X) from ⟨Y,hF.1⟩)

end Michael.Internal
