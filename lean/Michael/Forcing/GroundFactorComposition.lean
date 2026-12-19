module

public import Michael.Forcing.GroundFactorLaver
public import Michael.Forcing.GroundRelativeLaverComposition

/-!
# Composition via the actual quotient

An internal name works on a whole subcone of the prefix, not necessarily
on the original cone.  This local form still implies the absolute Laver
property for the longer order.  It is not the prefix-preserving property.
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

variable {w B W : M}

/-- A name for the slalom valid simultaneously in all prefix generics
through the projection of a stronger condition. -/
theorem GroundFactor.slalom_name (f : GroundFactor hg ho π S L Q Z)
    (hs : belongs (hg.embed ho s) Q)
    (ht : groundDecisionTable L s w B W) (hfin : groundActiveFinite hg ho π L s w B W)
    {g : GroundName P} (hw : groundWidth (hg.embed ho w) (hg.interpret ho.preorder g))
    (hl : groundLaver Q Z (hg.embed ho w)) :
    ∃ r p, graphAt L r s ∧ graphAt π r p ∧ p ∈ G ∧
      ∃ Y : GroundName P, ∀ (J : Set M) (hJ : GroundGeneric P R J), p ∈ J →
        groundSlalom (hJ.embed ho w) (hJ.interpret ho.preorder g) (hJ.interpret ho.preorder Y) ∧
        ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ J → groundDecision L r B W i d y →
          ∀ D, graphAt (hJ.interpret ho.preorder Y) (hJ.embed ho i) D → belongs (hJ.embed ho y) D := by
  obtain ⟨q,a,hqs,hqa,ha,Y,hY,hcover⟩ := f.local_slalom hs ht hfin hw hl
  obtain ⟨U,hU⟩ := ho.filter_name
  obtain ⟨Y,rfl⟩ := hg.interpret_surjective ho.preorder Y
  let v : Fin 9 → GroundName P :=
    ![ho.check π,ho.check L,ho.check w,ho.check B,ho.check W,U,g,ho.check q,Y]
  let φ : Code 9 := groundSlalomF 2 6 8 ⊓ allQ (impQ (belongsF 9 2)
    (allQ (impQ (graphAtF 8 9 10) (groundProjectedRowF 0 1 3 4 5 7 9 10))))
  have eq (J : Set M) (hJ : GroundGeneric P R J) :
      φ.Realize default (hJ.interpret ho.preorder ∘ v) ↔
      groundSlalom (hJ.embed ho w) (hJ.interpret ho.preorder g) (hJ.interpret ho.preorder Y) ∧
        ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ J → groundDecision L q B W i d y →
          ∀ D, graphAt (hJ.interpret ho.preorder Y) (hJ.embed ho i) D → belongs (hJ.embed ho y) D := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_groundSlalom,realize_belongs,realize_graphAt,
      realize_groundProjectedRow]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h i hi d p y hdp hp hd D hD
      exact (hJ.projected_row_iff ho (hU _ hJ) π L B W q i D).mp
        (h _ ((hJ.embed_mem ho i w).mpr hi) D hD) d p y hdp hp hd
    · intro h j hj D hD
      obtain ⟨i,hi,rfl⟩ := (hJ.belongs_embed_iff ho j w).mp hj
      exact (hJ.projected_row_iff ho (hU _ hJ) π L B W q i D).mpr
        (fun d p y hdp hp hd => h i hi d p y hdp hp hd D hD)
  obtain ⟨z,hz,hforce⟩ := (hg.truth ho.preorder φ v).mp ((eq _ hg).mpr ⟨hY,hcover⟩)
  obtain ⟨p,hp,hpa,hpz⟩ := hg.directed ha hz
  obtain ⟨r,hrq,hrp⟩ := f.projection.lift hqa hpa
  refine ⟨r,p,f.order.2.2 _ _ _ hrq hqs,hrp,hp,Y,?_⟩
  intro J hJ hp'
  have h := (eq _ hJ).mp ((hJ.truth ho.preorder φ v).mpr ⟨z,hJ.upward hp' hpz,hforce⟩)
  exact ⟨h.1,fun i hi d b y hdb hb hd => h.2 i hi d b y hdb hb
    ⟨f.order.2.2 _ _ _ hd.1 hrq,hd.2⟩⟩

/-- It suffices to have a prefix generic with a Laver quotient above
each prefix condition. The quotient may be given in any presentation
satisfying the carrier and restriction laws of GroundFactor. -/
theorem GroundProjection.compose_factor_laver [Countable M]
    (hπ : GroundProjection π S L P R) (hs : preorderOn S L)
    (ho : forcingOrder P R b) (hw : omegaSet w) (hl : groundLaver P R w)
    (hfib : ∀ p, belongs p P → ∃ G : Set M, ∃ hg : GroundGeneric P R G,
      p ∈ G ∧ ∃ Q Z, GroundFactor hg ho π S L Q Z ∧ groundLaver Q Z (hg.embed ho w)) :
    groundLaver S L w := by
  intro s hsS B W ht hfin f hf
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  obtain ⟨E,hE,he⟩ := ht.alphabet hs hsS hfin
  obtain ⟨C,D,hpack⟩ := hE.packets hw hg
  obtain ⟨a,ha,hsa,_⟩ := hπ.graph.2 s hsS
  obtain ⟨G,hG,haG,Q,Z,hfactor,hLav⟩ := hfib _ ha
  obtain ⟨r,p,hrs,hrp,hpG,Y,hY⟩ :=
    hfactor.slalom_name (g := ho.check g) (hfactor.active.mpr ⟨a,haG,hsa⟩)
      ht (hfin.active hG ho π) (hG.embed_width ho hg) hLav
  obtain ⟨q,hqp,heq⟩ := hl.thin_slalom_name ho (hG.domain hpG) hpack hsq Y
    (fun J hJ hp => (hY J hJ hp).1)
  obtain ⟨u,hur,huq⟩ := hπ.lift hrp hqp
  have hus := hs.2.2 _ _ _ hur hrs
  refine ⟨u,hus,?_⟩
  intro i hi a ha V hV
  obtain ⟨A,hA,hcap⟩ := heq i hi a ha
  apply hA.of_subset
  intro y hy
  obtain ⟨d,hdu,hd⟩ := (hV y).mp hy
  obtain ⟨k,hk,hdk,_⟩ := hπ.graph.2 d (hs.2.1 _ _ hdu).1
  obtain ⟨J,hkJ,hJ⟩ := exists_groundGeneric ho.preorder hk
  have hqJ := hJ.upward hkJ (hπ.mono hdk huq hdu)
  obtain ⟨T,hT,_⟩ := hE.1.entry hi
  have hyT := (he i T hT y).mpr ⟨d,hs.2.2 _ _ _ hdu hus,hd⟩
  exact hcap J hJ hqJ T y hT hyT ((hY J hJ (hJ.upward hqJ hqp)).2
    i hi d k y hdk hkJ ⟨hs.2.2 _ _ _ hdu hur,hd⟩)

end Michael.Internal
