module

public import Michael.Forcing.GroundRelativeLaverClip

/-!
# Composing absolute and relative Laver properties

Spend the square root of the width twice. A prefix slalom need not
be old. Its intersections with the old alphabets, however, are values
of a word over old finite sets of packets. Thin the packet decisions
in the prefix and take their row-wise union.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t p w B E g f C D π L S : M}

theorem groundLabelPackets.clip_name (h : groundLabelPackets w B E g C D)
    (ho : forcingOrder P R t) (hp : belongs p P) (Y : GroundName P)
    (hy : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder Y)) :
    ∃ z : GroundName P, ho.forcesFunction p z w C ∧
      ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
        groundLabelWord (hg.embed ho w) (hg.embed ho C) (hg.embed ho D)
          (hg.interpret ho.preorder z) ∧
        ∀ i U, graphAt (hg.interpret ho.preorder z) i U →
          groundLabelPacketClip (hg.embed ho E) (hg.interpret ho.preorder Y) i U := by
  let φ : Code 6 := groundLabelWordF 0 1 2 5 ⊓
    allQ (allQ (impQ (graphAtF 5 6 7) (groundLabelPacketClipF 3 4 6 7)))
  let v : Fin 5 → GroundName P := ![ho.check w,ho.check C,ho.check D,ho.check E,Y]
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder hp φ v (by
    intro G hg hpg
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_groundLabelWord,realize_graphAt,realize_groundLabelPacketClip]
    exact hg.clip_old_packets ho h (hy G hg hpg))
  simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundLabelWord,realize_graphAt,realize_groundLabelPacketClip] at hz
  refine ⟨z,?_,hz⟩
  let u : Fin 3 → GroundName P := ![z,ho.check w,ho.check C]
  have hv : Subtype.val ∘ u = ![z.val,(ho.check w).val,(ho.check C).val] := by
    funext i; fin_cases i <;> rfl
  unfold forcingOrder.forcesFunction
  rw [← hv]
  apply (groundForces_iff_generics ho.preorder hp _ u).mpr
  intro G hg hpg
  exact (realize_functionGraph _ _ _ _ _).mpr (hz G hg hpg).1.1

/-- Thin a name for a slalom, restricted to an old finite alphabet at
each i. This lemma only uses the absolute property of the prefix. -/
theorem groundLaver.thin_slalom_name (hl : groundLaver P R w)
    (ho : forcingOrder P R t) (hp : belongs p P) (h : groundLabelPackets w B E g C D)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (Y : GroundName P)
    (hy : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder Y)) :
    ∃ q, graphAt R q p ∧ ∀ i, belongs i w → ∀ a, graphAt f i a →
      ∃ V, embeds V a ∧ ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
        ∀ T y, graphAt E i T → belongs y T →
          (∀ S, graphAt (hg.interpret ho.preorder Y) (hg.embed ho i) S →
            belongs (hg.embed ho y) S) → belongs y V := by
  obtain ⟨z,hz,hclip⟩ := h.clip_name ho hp Y hy
  obtain ⟨W,ht,he⟩ := hz.table
  have hsub (i : M) (hi : belongs i w) (F : M) (hf : groundPossibilities R p C W i F)
      (T : M) (hT : graphAt D i T) : isSubset F T := by
    intro U hU
    obtain ⟨d,hdp,huc,hd⟩ := (hf U).mp hU
    obtain ⟨G,hdG,hg⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hdp).1
    have ht' := (hg.value_iff ho z i U).mpr
      ⟨d,hdG,(he d (hg.domain hdG) i hi U huc).mp hd⟩
    exact (hg.embed_mem ho U T).mp ((hclip G hg (hg.upward hdG hdp)).1.2 _ _ _ ht'
      ((hg.embed_graph ho D i T).mpr hT))
  obtain ⟨q,hqp,hthin⟩ := hl p hp C W ht (by
    intro i hi F hf
    obtain ⟨T,hT,_⟩ := h.packets.1.entry hi
    exact (h.packets.2 i T hT).2.1.of_subset (hsub i hi F hf T hT)) g h.width
  refine ⟨q,hqp,?_⟩
  intro i hi a ha
  obtain ⟨T,hT,_⟩ := h.packets.1.entry hi
  obtain ⟨_,b,_,hb,hrow⟩ := h.row i T hT
  obtain ⟨F,hF,_⟩ := ground_possibilities R q C W i
  obtain ⟨F',hF',_⟩ := ground_possibilities R p C W i
  have hFT : isSubset F T :=
    fun x hx => hsub i hi F' hF' T hT x (hF.mono ho.preorder hqp hF' x hx)
  obtain ⟨V,hV⟩ := ground_union F
  refine ⟨V,?_,?_⟩
  · obtain ⟨H,hH,_⟩ := ground_product b b
    obtain ⟨J,hJ,hJ'⟩ := ground_definable_function F F (sameF 0 1) (default : Fin 0 → M)
      Eq (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩)
      (fun _ hx _ h => h ▸ hx)
    apply embeds.trans _ (hsq i a b ha hb H hH)
    apply embeds_indexed_union_product hH (hthin i hi b hb F hF)
      (show functionOn J F from ⟨F,hJ⟩)
    · intro x hx y hxy
      obtain rfl := (hJ' x hx y).mp hxy
      exact ((hrow _).mp (hFT _ hx)).2
    · intro y hy
      obtain ⟨x,hx,hyx⟩ := (hV y).mp hy
      exact ⟨x,hx,x,(hJ' x hx x).mpr rfl,hyx⟩
  · intro G hg hq A y hA hyA hc
    let _ := hg.zfc ho
    obtain ⟨hw,hc'⟩ := hclip G hg (hg.upward hq hqp)
    obtain ⟨U,hU,hzu,_⟩ := hw.1.2 _ ((hg.embed_mem ho i w).mpr hi)
    obtain ⟨U,huc,rfl⟩ := (hg.belongs_embed_iff ho U C).mp hU
    obtain ⟨a',Y',ha',hY',hu'⟩ := hc' _ _ hzu
    obtain ⟨Q,hQ⟩ := h.alphabet.1
    have heu := (hg.embed_function ho hQ).single ((hg.embed_mem ho i w).mpr hi)
      ((hg.embed_graph ho E i A).mpr hA) ha'
    have hyu := (hg.embed_mem ho y U).mp ((hu' _).mpr
      ⟨heu ▸ (hg.embed_mem ho y A).mpr hyA,hc Y' hY'⟩)
    refine (hV y).mpr ⟨U,(hF U).mpr ?_,hyu⟩
    obtain ⟨d,hd,hdz⟩ := (hg.value_iff ho z i U).mp hzu
    obtain ⟨r,hr,hrq,hrd⟩ := hg.directed hq hd
    have hval : ho.decidesValue r z i U :=
      groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
        (v := ![z.val,(ho.check i).val,(ho.check U).val]) hdz ho.preorder hrd
    exact ⟨r,hrq,huc,(he r (hg.domain hr) i hi U huc).mpr hval⟩

/-- One composition step for arbitrary projections. In particular, the
Laver property now propagates from a prefix to its immediate successor.
No assumption of a lower bound for an infinite sequence is used. -/
theorem groundRelativeLaver.compose {ho : forcingOrder P R t}
    (h : groundRelativeLaver ho L π w)
    (hπ : GroundProjection π S L P R) (hs : preorderOn S L)
    (hw : omegaSet w) (hl : groundLaver P R w) : groundLaver S L w := by
  intro s hsS B W ht hfin f hf
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  obtain ⟨E,hE,he⟩ := ht.alphabet hs hsS hfin
  obtain ⟨C,D,hpack⟩ := hE.packets hw hg
  obtain ⟨p,hp,hsp,_⟩ := hπ.graph.2 s hsS
  obtain ⟨r,hrs,hrp,Y,hY⟩ := h s p hsp B W ht (ho.check g)
    (fun _ hk _ => ⟨hfin.active hk ho π,hk.embed_width ho hg⟩)
  obtain ⟨q,hqp,heq⟩ := hl.thin_slalom_name ho hp hpack hsq Y (fun G hk hpg => (hY G hk hpg).1)
  obtain ⟨u,hur,huq⟩ := hπ.lift hrp hqp
  have hus := hs.2.2 _ _ _ hur hrs
  refine ⟨u,hus,?_⟩
  intro i hi a ha V hV
  obtain ⟨A,hA,hcap⟩ := heq i hi a ha
  apply hA.of_subset
  intro y hy
  obtain ⟨d,hdu,hd⟩ := (hV y).mp hy
  obtain ⟨k,hk,hdk,_⟩ := hπ.graph.2 d (hs.2.1 _ _ hdu).1
  obtain ⟨G,hkG,hG⟩ := exists_groundGeneric ho.preorder hk
  have hqG := hG.upward hkG (hπ.mono hdk huq hdu)
  obtain ⟨T,hT,_⟩ := hE.1.entry hi
  have hyT := (he i T hT y).mpr ⟨d,hs.2.2 _ _ _ hdu hus,hd⟩
  exact hcap G hG hqG T y hT hyT ((hY G hG (hG.upward hqG hqp)).2
    i hi d k y hdk hkG ⟨hs.2.2 _ _ _ hdu hur,hd⟩)

end Michael.Internal
