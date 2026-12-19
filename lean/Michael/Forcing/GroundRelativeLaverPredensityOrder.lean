module

public import Michael.Forcing.GroundRelativeLaverPredensityInterpret

/-!
# A name for the order on the actual quotient

We only need agreement on graph entries; arbitrary non-pair junk
in the relation code has no effect on the statements about words.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {t x v : M} {G : Set M} {hg : GroundGeneric P R G}
variable {ho : forcingOrder P R t} {Q' Z' : hg.Extension ho.preorder}

def groundActiveOrder (π L U Z : M) : Prop :=
  ∀ r s, graphAt Z r s ↔ graphAt L r s ∧ ∃ d, graphAt π r d ∧ belongs d U

def groundActiveOrderF : Code 4 :=
  allQ (allQ (iffQ (graphAtF 3 4 5) (graphAtF 1 4 5 ⊓
    exQ (graphAtF 0 4 6 ⊓ belongsF 6 2))))

omit [M ⊨ ZFC.theory] in
theorem realize_groundActiveOrder (a : Empty → M) (u : Fin 4 → M) :
    groundActiveOrderF.Realize a u ↔ groundActiveOrder (u 0) (u 1) (u 2) (u 3) := by
  simp only [groundActiveOrderF,groundActiveOrder,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
  rfl

theorem GroundFactor.active_order (f : GroundFactor hg ho π S L Q' Z')
    {J : hg.Extension ho.preorder} (hJ : ∀ a, belongs (hg.embed ho a) J ↔ a ∈ G) :
    groundActiveOrder (hg.embed ho π) (hg.embed ho L) J Z' := by
  let _ := hg.zfc ho
  intro r s
  constructor
  · intro hrs
    obtain ⟨x,c,hxc,hc,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hrs).1
    exact ⟨((f.rel _ _).mp hrs).2.2,_,(hg.embed_graph ho _ _ _).mpr hxc,(hJ c).mpr hc⟩
  · rintro ⟨h,d,hd,he⟩
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (hg.graph_embed_iff ho L r s).mp h
    obtain ⟨z,c,hzc,hzx,rfl⟩ := (hg.graph_embed_iff ho π _ d).mp hd
    obtain rfl := hg.embed_injective ho hzx
    exact f.up (f.active.mpr ⟨c,(hJ c).mp he,hzc⟩) hxy

theorem GroundProjection.order_name [Countable M]
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L) (ho : forcingOrder P R t) :
    ∃ N : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G) Q' Z',
      GroundFactor hg ho π S L Q' Z' → ∀ r s,
        graphAt (hg.interpret ho.preorder N) r s ↔ graphAt Z' r s := by
  obtain ⟨J,hJ⟩ := ho.filter_name
  obtain ⟨N,hN⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 groundActiveOrderF
    ![ho.check π,ho.check L,J] (by
      intro G hg _
      obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
      exact ⟨Z',(realize_groundActiveOrder _ _).mpr (f.active_order (hJ G hg))⟩)
  refine ⟨N,?_⟩
  intro G hg Q' Z' f r s
  have h : groundActiveOrder (hg.embed ho π) (hg.embed ho L)
      (hg.interpret ho.preorder J) (hg.interpret ho.preorder N) :=
    (realize_groundActiveOrder _ _).mp (hN G hg (hg.top_mem ho))
  exact (h r s).trans (f.active_order (hJ G hg) r s).symm

omit [M ⊨ ZFC.theory] in
theorem groundRowWord.change_order (h : groundRowWord w L b B W x v)
    (e : ∀ r s, graphAt L r s ↔ graphAt Z r s) : groundRowWord w Z b B W x v := by
  refine ⟨h.1,?_⟩
  intro k hk
  obtain ⟨r,hr,he⟩ := h.2 k hk
  refine ⟨r,(e _ _).mp hr,?_⟩
  intro i y hi hy
  obtain ⟨t,ht,hrt,htb,hd⟩ := he i y hi hy
  exact ⟨t,(e _ _).mp ht,(e _ _).mp hrt,(e _ _).mp htb,hd⟩

end Michael.Internal
