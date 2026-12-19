module

public import Michael.Forcing.GroundRelativeLaverPredensityTables

/-!
# Realizing an initial segment and retaining it across quotients

The prefix belongs to the internal omega, not necessarily the standard
part. A single label in a prescribed dense set realizes that whole
prefix. Any interpretation in a later quotient over this label agrees
with those letters, whether or not the orders are separative.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {x k t c y i D : M} {G : Set M} {hg : GroundGeneric P R G}
variable {ho : forcingOrder P R t} {Q' Z' : hg.Extension ho.preorder}

def groundWordBlock (L b B W k s v : M) : Prop :=
  ∀ i y, belongs i k → graphAt v i y → groundRowBelow L b B W i s y

def groundWordBlockF {n : ℕ} (L b B W k s v : Fin n) : Code n :=
  groundReindex (allQ (allQ (impQ (belongsF 7 4) (impQ (graphAtF 6 7 8)
    (groundRowBelowF 0 1 2 3 7 5 8))))) ![L,b,B,W,k,s,v]

theorem realize_groundWordBlock {n : ℕ} (L b B W k s v : Fin n) (a : Empty → M) (u : Fin n → M) :
    (groundWordBlockF L b B W k s v).Realize a u ↔
      groundWordBlock (u L) (u b) (u B) (u W) (u k) (u s) (u v) := by
  simp only [groundWordBlockF,groundWordBlock,realize_groundReindex,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_graphAt,realize_groundRowBelow]
  rfl

theorem GroundFactor.word_block (f : GroundFactor hg ho π S L Q' Z')
    {v : hg.Extension ho.preorder}
    (hv : groundRowWord (hg.embed ho w) Z' (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho x) v)
    (hd : groundDense S L D) (hk : belongs k w) :
    ∃ s a, belongs s D ∧ graphAt L s x ∧ graphAt π s a ∧ a ∈ G ∧
      groundWordBlock (hg.embed ho L) (hg.embed ho b) (hg.embed ho B)
        (hg.embed ho W) (hg.embed ho k) (hg.embed ho s) v := by
  obtain ⟨r,hrx,hseg⟩ := hv.2 _ ((hg.embed_mem ho k w).mpr hk)
  obtain ⟨r₀,c,hrc,hcg,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hrx).1
  obtain ⟨s,a,hsD,hsr,hsa,hag⟩ :=
    f.projection.dense_in_fiber f.order ho.preorder hd hg hrc hcg
  refine ⟨s,a,hsD,f.order.2.2 _ _ _ hsr (f.down hrx),hsa,hag,?_⟩
  intro i y hi hy
  obtain ⟨u,_,hru,hu⟩ := hseg i y hi hy
  obtain ⟨u₀,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hru).2
  exact ⟨_,(hg.embed_graph ho _ _ _).mpr (f.order.2.2 _ _ _ hsr (f.down hru)),
    ((f.rel _ _).mp hu.1).2.2,hu.2⟩

theorem GroundGeneric.row_below_iff (hg : GroundGeneric P R G) (ho : forcingOrder P R t) :
    groundRowBelow (hg.embed ho L) (hg.embed ho b) (hg.embed ho B)
      (hg.embed ho W) (hg.embed ho i) (hg.embed ho s) (hg.embed ho y) ↔
    groundRowBelow L b B W i s y := by
  constructor
  · rintro ⟨u,hu,hd⟩
    obtain ⟨r,q,hrq,hr,rfl⟩ := (hg.graph_embed_iff ho L _ _).mp hu
    obtain rfl := hg.embed_injective ho hr
    exact ⟨q,hrq,(hg.embed_decision ho L b B W i q y).mp hd⟩
  · rintro ⟨u,hu,hd⟩
    exact ⟨_,(hg.embed_graph ho _ _ _).mpr hu,(hg.embed_decision ho L b B W i u y).mpr hd⟩

theorem GroundFactor.word_agree (f : GroundFactor hg ho π S L Q' Z')
    (ht : groundDecisionTable L b w B W) (hw : omegaSet w)
    {v : hg.Extension ho.preorder}
    (hv : groundRowWord (hg.embed ho w) Z' (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho s) v)
    (hi : belongs i w) (hy : groundRowBelow L b B W i s y) :
    graphAt v (hg.embed ho i) (hg.embed ho y) := by
  obtain ⟨r,_,z,hrs,_,_,hiz,hrz⟩ := f.word_letter hw hi hv
  have e := hy.compatible f.order (ht i hi) hrz
    ⟨r,f.order.1 _ (f.order.2.1 _ _ hrs).1,hrs⟩
  exact e ▸ hiz

end Michael.Internal
