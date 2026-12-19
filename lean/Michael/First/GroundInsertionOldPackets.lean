module

public import Michael.First.GroundInsertionOldPullback
public import Michael.Forcing.GroundRelativeLaverClip
public import Michael.First.GroundLabelLaver

/-! # Actual ground lists, not merely bounds on the size of each row

A finite-alphabet word in a fixed extension is captured by a single
ground slalom. Applying this to a word of finite packets and taking
their unions gives one ground list for all rows of a new list.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p w B E g f C D I : M} {G : Set M}

/-- A definable dense set of conditions making all the rows thin.
The condition obtained is in the given generic. -/
theorem GroundGeneric.meet_thin_rows (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hl : groundLaver P R w) (hp : p ∈ G) {W : M}
    (ht : groundDecisionTable R p w B W) (hfin : groundFiniteRows R p w B W)
    (hwidth : groundWidth w g) :
    ∃ q ∈ G, groundThinRows R q w B W g := by
  obtain ⟨S,hS⟩ := ground_separate P (groundThinRowsF 0 5 1 2 3 4) ![R,w,B,W,g]
  simp only [realize_groundThinRows] at hS
  change ∀ q, belongs q S ↔ belongs q P ∧ groundThinRows R q w B W g at hS
  obtain ⟨q,hq,hqS⟩ := hg.local_meet ho.preorder hp S (by
    intro r hr hrp
    obtain ⟨q,hqr,hq⟩ := hl r hr B W (ht.strengthen ho.preorder hrp) (by
      intro i hi V hV
      obtain ⟨U,hU,_⟩ := ground_possibilities R p B W i
      exact (hfin i hi U hU).of_subset (hV.mono ho.preorder hrp hU)) g hwidth
    exact ⟨q,hqr,(hS q).mpr ⟨(ho.2.1 _ _ hqr).1,hq⟩⟩)
  exact ⟨q,hq,((hS q).mp hqS).2⟩

theorem GroundGeneric.old_word_slalom [Countable M]
    (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hl : groundLaver P R w) (hw : groundWidth w g) (hE : groundLabelAlphabet w B E)
    {z : hg.Extension ho.preorder}
    (hz : groundLabelWord (hg.embed ho w) (hg.embed ho B) (hg.embed ho E) z) :
    ∃ I, groundSlalom w g I ∧ (∀ i V T, graphAt I i V → graphAt E i T → isSubset V T) ∧
      ∀ i y, graphAt z (hg.embed ho i) (hg.embed ho y) → ∀ V, graphAt I i V → belongs y V := by
  let _ := hg.zfc ho
  obtain ⟨z,rfl⟩ := hg.interpret_surjective ho.preorder z
  let φ : Code 4 := groundLabelWordF 0 1 2 3
  let v : Fin 4 → GroundName P := ![ho.check w,ho.check B,ho.check E,z]
  obtain ⟨p,hp,hforce⟩ := (hg.truth ho.preorder φ v).mp
    ((realize_groundLabelWord _ _ _ _ _ _).mpr hz)
  obtain ⟨s,hs,hfun⟩ := (hg.function_iff ho z w B).mp hz.1
  obtain ⟨r,hr,hrp,hrs⟩ := hg.directed hp hs
  obtain ⟨W,ht,he⟩ := hfun.table
  have hsub (i : M) (hi : belongs i w) (V : M) (hV : groundPossibilities R r B W i V)
      (T : M) (hT : graphAt E i T) : isSubset V T := by
    intro y hy
    obtain ⟨d,hdr,hyB,hdy⟩ := (hV y).mp hy
    obtain ⟨H,hdH,hH⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hdr).1
    have hword := (hH.truth ho.preorder φ v).mpr
      ⟨p,hH.upward (hH.upward hdH hdr) hrp,hforce⟩
    have hz' : groundLabelWord (hH.embed ho w) (hH.embed ho B) (hH.embed ho E)
        (hH.interpret ho.preorder z) := (realize_groundLabelWord _ _ _ _ _ _).mp hword
    have hval := (hH.value_iff ho z i y).mpr
      ⟨d,hdH,(he d (hH.domain hdH) i hi y hyB).mp hdy⟩
    exact (hH.embed_mem ho y T).mp (hz'.2 _ _ _ hval ((hH.embed_graph ho E i T).mpr hT))
  obtain ⟨q,hq,hthin⟩ := hg.meet_thin_rows ho hl hr (ht.strengthen ho.preorder hrs) (by
    intro i hi V hV
    obtain ⟨T,hT,_⟩ := hE.1.entry hi
    exact (hE.2 _ _ hT).2.1.of_subset (hsub i hi V hV T hT)) hw
  obtain ⟨u,hu,huq,hur⟩ := hg.directed hq hr
  obtain ⟨I,hI,hrow⟩ := (hthin.mono ho.preorder huq).slalom
  refine ⟨I,hI,?_,?_⟩
  · intro i V T hV hT
    obtain ⟨U,hU,_⟩ := ground_possibilities R r B W i
    exact fun x hx => hsub i (hI.1.domain hV) U hU T hT x
      ((hrow i V hV).mono ho.preorder hur hU x hx)
  · intro i y hiy V hV
    obtain ⟨d,hd,hdec⟩ := (hg.value_iff ho z i y).mp hiy
    obtain ⟨a,ha,hau,had⟩ := hg.directed hu hd
    have hval : ho.decidesValue a z i y :=
      groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
        (v := ![z.val,(ho.check i).val,(ho.check y).val]) hdec ho.preorder had
    have hi := hI.1.domain hV
    have hyB := (hg.embed_mem ho y B).mp (hz.1.value ((hg.embed_mem ho i w).mpr hi) hiy)
    exact (hrow i V hV y).mpr ⟨a,hau,hyB,(he a (hg.domain ha) i hi y hyB).mpr hval⟩

/-- No choice of a branch is made here. Empty packets and empty rows
are permitted, and the union is formed inside the ground. -/
theorem groundLabelPackets.union_slalom (h : groundLabelPackets w B E g C D)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hI : groundSlalom w g I) (hsub : ∀ i V T, graphAt I i V → graphAt D i T → isSubset V T) :
    ∃ J, groundSlalom w f J ∧ (∀ i U S, graphAt J i U → graphAt E i S → isSubset U S) ∧
      ∀ i V U, graphAt I i V → graphAt J i U → unionSet U V := by
  obtain ⟨J,hJ,he⟩ := ground_uniformize w (exQ (graphAtF 0 1 3 ⊓ unionSetF 2 3)) ![I] (by
    intro i hi
    obtain ⟨V,hV,_⟩ := hI.1.entry hi
    obtain ⟨U,hU⟩ := ground_union V
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_unionSet]
    exact ⟨U,V,hV,hU⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_unionSet] at he
  change ∀ i U, graphAt J i U → ∃ V, graphAt I i V ∧ unionSet U V at he
  refine ⟨J,⟨hJ,?_⟩,?_,?_⟩
  · intro i U hU a ha
    obtain ⟨V,hV,hu⟩ := he i U hU
    obtain ⟨T,hT,_⟩ := h.packets.1.entry (hJ.domain hU)
    obtain ⟨_,b,_,hb,hrow⟩ := h.row i T hT
    obtain ⟨W,hW,_⟩ := ground_product b b
    obtain ⟨F,hF,hF'⟩ := ground_definable_function V V (sameF 0 1) (default : Fin 0 → M)
      Eq (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩)
      (fun _ hx _ h => h ▸ hx)
    apply embeds.trans _ (hsq i a b ha hb W hW)
    apply embeds_indexed_union_product hW (hI.2 i V hV b hb) (show functionOn F V from ⟨V,hF⟩)
    · intro x hx y hxy
      obtain rfl := (hF' x hx y).mp hxy
      exact ((hrow _).mp (hsub i V T hV hT x hx)).2
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := (hu x).mp hx
      exact ⟨y,hy,y,(hF' y hy y).mpr rfl,hxy⟩
  · intro i U S hU hS x hx
    obtain ⟨V,hV,hu⟩ := he i U hU
    obtain ⟨T,hT,_⟩ := h.packets.1.entry (hJ.domain hU)
    obtain ⟨S',_,hS',_,hrow⟩ := h.row i T hT
    obtain rfl := h.alphabet.1.single hS hS'
    obtain ⟨y,hy,hxy⟩ := (hu x).mp hx
    exact ((hrow _).mp (hsub i V T hV hT y hy)).1 x hxy
  · intro i V U hV hU
    obtain ⟨V',hV',hu⟩ := he i U hU
    obtain rfl := hI.1.single hV hV'
    exact hu

/-- On every finite alphabet the intersection of a new slalom with that
alphabet is covered by a single old slalom, at the squared width. -/
theorem GroundGeneric.old_packet_slalom [Countable M]
    (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hl : groundLaver P R w) (h : groundLabelPackets w B E g C D)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    {Y : hg.Extension ho.preorder}
    (hy : groundSlalom (hg.embed ho w) (hg.embed ho g) Y) :
    ∃ J, groundSlalom w f J ∧ (∀ i U S, graphAt J i U → graphAt E i S → isSubset U S) ∧
      ∀ i S U, graphAt E i S → graphAt J i U → ∀ V, graphAt Y (hg.embed ho i) V →
        ∀ x, belongs x (hg.embed ho S) → belongs x V → belongs x (hg.embed ho U) := by
  let _ := hg.zfc ho
  obtain ⟨z,hz,hclip⟩ := hg.clip_old_packets ho h hy
  obtain ⟨I,hI,hsub,hcov⟩ := hg.old_word_slalom ho hl h.width h.packets hz
  obtain ⟨J,hJ,hsub',hu⟩ := h.union_slalom hsq hI hsub
  refine ⟨J,hJ,hsub',?_⟩
  intro i S U hS hU V hV x hx hxV
  have hi := hJ.1.domain hU
  obtain ⟨Z,hZ,hzZ,_⟩ := hz.1.2 _ ((hg.embed_mem ho i w).mpr hi)
  obtain ⟨Z,_,rfl⟩ := (hg.belongs_embed_iff ho Z C).mp hZ
  obtain ⟨T,V',hT,hV',hc⟩ := hclip _ _ hzZ
  obtain ⟨E',hE'⟩ := h.alphabet.1
  obtain rfl := (hg.embed_function ho hE').single ((hg.embed_mem ho i w).mpr hi)
    hT ((hg.embed_graph ho E i S).mpr hS)
  obtain rfl := hy.1.single hV hV'
  have hxZ := (hc x).mpr ⟨hx,hxV⟩
  obtain ⟨x,hx',rfl⟩ := (hg.belongs_embed_iff ho x Z).mp hxZ
  obtain ⟨Q,hQ,_⟩ := hI.1.entry hi
  exact (hg.embed_mem ho x U).mpr ((hu i Q U hQ hU x).mpr ⟨Z,hcov i Z hzZ Q hQ,hx'⟩)

end Michael.Internal
