module

public import Michael.First.GroundInsertionOldFusion
public import Michael.First.GroundInsertionRealizeCompact
public import Michael.First.GroundLabelProper
public import Michael.First.GroundLabelLaver

/-!
# First forcing, with closed sets coded by their binary trees

The dense-set and finite-front arguments below specialize and extend
GroundInsertionOldDense, GroundInsertionDense and GroundInsertionRealize.
They use the original definition of the label order throughout.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.Article

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A d X D R a I T N z P Q : M} {G : Set M}

/-- A binary tree coding a closed nowhere dense set omits an extension
of every finite word. No pruning or downward closure is needed here. -/
def Omits (A T : M) : Prop :=
  ∀ u, belongs u A → ∃ s, belongs s A ∧ isSubset u s ∧ ¬ belongs s T

/-- A path in the extension, tested on every old finite initial segment. -/
def Branch (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (T : M) (b : hg.Extension H.order.preorder) : Prop :=
  ∀ n, belongs n w → ∀ s, functionOn s n → isSubset (hg.embed H.order s) b → belongs s T

/-- The label bound works for every omission code, independently of
any width sequence. This is the density argument of bound_passing_addresses. -/
theorem bound_omission (hg : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R) (hI : groundAddressOmission A I)
    {y : hg.Extension H.order.preorder} (hy : hg.realizesLabel H y) :
    ∃ r, functionGraph r w w ∧ ∀ s k, graphAt d s k → groundAddressPasses I s →
      groundLabelBelow y (hg.embed H.order k) (hg.embed H.order r) (hg.embed H.order k) := by
  let _ := hg.zfc H.order
  let φ : Code 4 := exQ (functionGraphF 4 0 0 ⊓ allQ (impQ (belongsF 5 3)
    (groundAddressBoundF 1 2 4 5)))
  obtain ⟨B,hB⟩ := ground_separate D φ ![w,I,d]
  simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionGraph,
    realize_belongs,realize_groundAddressBound] at hB
  change ∀ Q, belongs Q B ↔ belongs Q D ∧ ∃ r, functionGraph r w w ∧
    ∀ y, belongs y Q → groundAddressBound I d r y at hB
  have den : groundDense D R B := by
    refine ⟨fun _ h => ((hB _).mp h).1,?_⟩
    intro P hP
    obtain ⟨Q,r,hQ,hr,hall⟩ := H.address_refinement hI hP
    exact ⟨Q,(hB Q).mpr ⟨((H.2.2.at_iff Q P).mp hQ).1,r,hr,hall⟩,hQ⟩
  obtain ⟨Q,hQ,hQB⟩ := hg.meet B den
  obtain ⟨_,r,hr,hall⟩ := (hB Q).mp hQB
  refine ⟨r,hr,?_⟩
  intro s k hsk hs x v hx hv
  have hk := H.1.index.1.value (H.1.indexDomain.domain hsk) hsk
  obtain ⟨x,_,rfl⟩ := (hg.belongs_embed_iff H.order x w).mp
    (hy.1.value ((hg.embed_mem H.order k w).mpr hk) hx)
  obtain ⟨P,hP,hfix⟩ := (hy.2 k hk x).mp hx
  obtain ⟨U,hU,hUQ,hUP⟩ := hg.directed hQ hP
  obtain ⟨z,hz⟩ := ((H.2.1 U).mp (hg.domain hU)).2.1
  have hq := ((H.2.2.at_iff U Q).mp hUQ).2.2 _ hz
  have hp := ((H.2.2.at_iff U P).mp hUP).2.2 _ hz
  exact hg.embed_below H.order (hall z hq s k hsk hs) _ _
    ((hg.embed_graph H.order z k x).mpr (hfix z hp)) hv

/-- One old function bounds every branch through the given tree,
including branches added by the current forcing. -/
theorem bound_tree (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    {C y B L S F : hg.Extension H.order.preorder} (hy : hg.realizesLabel H y)
    (hmap : groundOutputMap (hg.embed H.order w) (hg.embed H.order A) B (hg.embed H.order d)
      C L (hg.embed H.order a) y S F) (hT : Omits A T) :
    ∃ h, functionGraph h w w ∧ ∀ b f, graphAt F b f → Branch hg H T b →
      ∀ i, belongs i (hg.embed H.order w) → groundLabelBelow f i (hg.embed H.order h) i := by
  let φ : Code 3 := sameF 0 2
  have hφ (n V : M) : φ.Realize default (Fin.snoc (Fin.snoc ![T] n) V) ↔ T = V :=
    realize_same _ _ _ _
  obtain ⟨I,⟨Y,hY⟩,hi⟩ := ground_uniformize w φ ![T] (by
    intro n _
    exact ⟨T,(hφ n T).mpr rfl⟩)
  simp only [hφ] at hi
  have hI : groundAddressOmission A I := by
    intro u hu
    obtain ⟨s,hs,hus,hn⟩ := hT u hu
    obtain ⟨n,hwn,hon⟩ := H.1.address hs
    obtain ⟨V,_,hv,_⟩ := hY.2 n hwn
    refine ⟨s,hs,hus,fun hp => hn ?_⟩
    rw [hi n V hv]
    exact hp n V s hv ⟨hon,fun _ h => h⟩
  obtain ⟨r,hr,hb⟩ := bound_omission hg H hI hy
  obtain ⟨h,hh,hm⟩ := hg.old_output_majorant H hmap hr hb
  refine ⟨h,hh,?_⟩
  intro b f hbf hbr
  apply hm b f hbf
  intro s hs i V u hv hu
  rw [← hi i V hv]
  have hiw := (show functionOn I w from ⟨Y,hY⟩).domain hv
  exact hbr i hiw u hu.1 (fun p hp => hs p (((hg.embed_subset H.order u s).mpr hu.2) p hp))

theorem output_injective {B C L y S F : M}
    (h : groundOutputMap w A B d C L a y S F) : injectiveGraph F S C := by
  refine ⟨h.binaryMap.map,?_⟩
  rintro b c f ⟨hb,hc⟩
  have hf : functionOn F S := ⟨C,h.binaryMap.map⟩
  have h1 : functionOn b w := ⟨B,(h.binaryMap.source _).mp (hf.domain hb)⟩
  have h2 : functionOn c w := ⟨B,(h.binaryMap.source _).mp (hf.domain hc)⟩
  exact h1.ext h2 (h.reflect hb hc (samePrefix.refl f w))

/-- A version of insertion_fronts for a specified condition and a specified z. -/
theorem fixed_fronts (hG : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (hP : P ∈ G) (hin : ∀ y, belongs y P → groundLabelInsert w A d a z N y) :
    ∀ k, belongs k w → ∃ Q ∈ G, graphAt R Q P ∧
      ∃ u m s, belongs u A ∧ functionOn u k ∧ belongs m w ∧
        groundLabelBound d k m ∧ functionGraph s m w ∧
        ∀ y, belongs y Q → isSubset s y ∧ groundLabelFront d a z N u y := by
  intro k hk
  obtain ⟨m,hm,hbound⟩ := H.1.bound hk
  obtain ⟨T,hT,s,hs,hfix⟩ := hG.label_prefix H hm
  obtain ⟨Q,hQ,hqp,hqt⟩ := hG.directed hP hT
  have hsub := ((H.2.2.at_iff Q P).mp hqp).2.2
  have hsub' := ((H.2.2.at_iff Q T).mp hqt).2.2
  have hc := (H.2.1 Q).mp (hG.domain hQ)
  obtain ⟨x,hx⟩ := hc.2.1
  obtain ⟨u,hu,hku,hfront⟩ := hin x (hsub _ hx) k hk
  refine ⟨Q,hQ,hqp,u,m,s,hu,hku,hm,hbound,hs,fun y hy => ?_⟩
  have hsy := hfix _ (hsub' _ hy)
  exact ⟨hsy,hfront.transfer H.1 hbound hku hk (hc.1.1 _ hy) ⟨w,hs⟩
    (hfix _ (hsub' _ hx)) hsy⟩

theorem fixed_insert {hg : GroundGeneric D R G} {H : groundLabelOrder w A d X D R}
    {y : hg.Extension H.order.preorder} (hy : hg.realizesLabel H y)
    (hP : P ∈ G) (hin : ∀ x, belongs x P → groundLabelInsert w A d a z N x) :
    groundLabelInsert (hg.embed H.order w) (hg.embed H.order A) (hg.embed H.order d)
      (hg.embed H.order a) (hg.embed H.order z) (hg.embed H.order N) y := by
  let ho := H.order
  let _ := hg.zfc ho
  obtain ⟨B,hB,_⟩ := ground_functions (hg.embed ho w) (hg.embed ho w)
  have hspace := hg.label_space_extension H (B := B) hB
  have hall := fixed_fronts hg H hP hin
  intro k hk
  obtain ⟨k,hk0,rfl⟩ := (hg.belongs_embed_iff ho k w).mp hk
  obtain ⟨Q,hQ,_,u,m,s,hu,huk,hm,hbound,hs,h⟩ := hall k hk0
  obtain ⟨_,⟨x,hx⟩,_⟩ := (H.2.1 Q).mp (hg.domain hQ)
  obtain ⟨hsx,hfront⟩ := h x hx
  obtain ⟨C,huC⟩ := huk
  have hu' : functionOn (hg.embed ho u) (hg.embed ho k) := ⟨_,hg.embed_function ho huC⟩
  refine ⟨hg.embed ho u,(hg.embed_mem ho u A).mpr hu,hu',?_⟩
  have hb : groundLabelBound (hg.embed ho d) (hg.embed ho k) (hg.embed ho m) := by
    intro v j l hdl hv hj
    obtain ⟨v,l,hdl0,rfl,rfl⟩ := (hg.graph_embed_iff ho d v l).mp hdl
    obtain ⟨j0,hj0,hv0⟩ := H.1.address (H.1.indexDomain.domain hdl0)
    obtain ⟨C,hc⟩ := hv0
    have ej : j = hg.embed ho j0 := by
      apply extensionality
      intro i
      constructor
      · intro hi
        obtain ⟨c,hc',_⟩ := hv.entry hi
        exact (show functionOn _ _ from ⟨_,hg.embed_function ho hc⟩).domain hc'
      · intro hi
        obtain ⟨c,_,hc',_⟩ := (hg.embed_function ho hc).2 i hi
        exact hv.domain hc'
    subst j
    exact (hg.embed_mem ho l m).mpr
      (hbound v j0 l hdl0 ⟨C,hc⟩ ((hg.embed_subset ho j0 k).mp hj))
  have hsy : isSubset (hg.embed ho s) y := by
    intro pair hp
    obtain ⟨p,hp0,rfl⟩ := (hg.belongs_embed_iff ho pair s).mp hp
    obtain ⟨i,hi,b,_,hpair⟩ := hs.1 p hp0
    apply (graphAt_iff ((hg.embed_pair ho p i b).mpr hpair) y).mp
    apply (hy.2 i (H.1.1.transitive m hm i hi) b).mpr
    exact ⟨Q,hQ,fun x' hx' => ⟨p,(h x' hx').1 p hp0,hpair⟩⟩
  exact (hg.embed_front H hk0 ⟨C,huC⟩ hfront).transfer hspace hb hu' hk
    ((hB y).mpr hy.1) ⟨_,hg.embed_function ho hs⟩ ((hg.embed_subset ho s x).mpr hsx) hsy

/-- Lemma 3.1 in generic semantics. Every generic containing Q works
for the generic output map, with the delay chosen before z. -/
theorem lemma_3_1 (H : groundLabelOrder w A d X D R) (hp : belongs P D)
    (ha : functionGraph a w w) :
    ∃ q, groundBairePlus w q ∧ ∀ z, functionGraph z w w → groundUltraMono z →
      groundGap w z a q → ∃ Q, graphAt R Q P ∧
        ∀ G (hg : GroundGeneric D R G), Q ∈ G →
        ∀ C y B L S F : hg.Extension H.order.preorder, hg.realizesLabel H y →
        groundOutputMap (hg.embed H.order w) (hg.embed H.order A) B (hg.embed H.order d)
          C L (hg.embed H.order a) y S F →
        ∃ b f, graphAt F b f ∧ groundEventuallyLE (hg.embed H.order z) f (hg.embed H.order w) := by
  obtain ⟨q,N,hq,hN,ins⟩ := H.insertion hp ha
  refine ⟨q,⟨hq.1,hq.2.2⟩,?_⟩
  intro z hz hm hgap
  obtain ⟨Q,hQ,hins⟩ := ins z hz hm hgap
  refine ⟨Q,hQ,?_⟩
  intro G hg hG C y B L S F hy hmap
  let _ := hg.zfc H.order
  obtain ⟨e,o,he,ho,hB⟩ := hmap.coding.binary
  obtain ⟨b,hb,hfront⟩ := (fixed_insert hy hG hins).path hmap.binaryMap.omega he ho hB
    hmap.coding.words
  obtain ⟨f,_,hbf,_⟩ := hmap.binaryMap.map.2 b ((hmap.binaryMap.source b).mpr hb)
  exact ⟨b,f,hbf,hmap.inserts hbf ((hg.embed_mem H.order N w).mpr hN) hfront⟩

/-- The whole conclusion of Theorem 1.5 for a prescribed generic filter.
The same F handles all old families and all old closed-set codes.
The agreement of prefixes is a modulus of continuity. -/
def FirstMap (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R) (a : M) : Prop :=
  ∃ C B S F : hg.Extension H.order.preorder,
    groundBinaryMap (hg.embed H.order w) B S C F ∧ injectiveGraph F S C ∧
    (∀ b f, graphAt F b f → ∀ i, belongs i (hg.embed H.order w) →
      ∀ j, graphAt f i j → isSubset i j) ∧
    (∀ Z, (∀ q, groundBairePlus w q → ∃ z, belongs z Z ∧ functionGraph z w w ∧
      groundUltraMono z ∧ groundGap w z a q) →
        ∃ z, belongs z Z ∧ ∃ b f, graphAt F b f ∧
          groundEventuallyLE (hg.embed H.order z) f (hg.embed H.order w)) ∧
    ∀ T, Omits A T → ∃ h, functionGraph h w w ∧
      ∀ b f, graphAt F b f → Branch hg H T b → ∀ i, belongs i (hg.embed H.order w) →
        groundLabelBelow f i (hg.embed H.order h) i

theorem first_map (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (ha : functionGraph a w w) (hid : ∀ i, belongs i w → graphAt a i i) :
    FirstMap hg H a := by
  let _ := hg.zfc H.order
  obtain ⟨C,hC,_⟩ := ground_functions (hg.embed H.order w) (hg.embed H.order w)
  obtain ⟨K,_,_,_,_,_,ins,y,B,L,S,F,hy,hmap,hK⟩ := hg.insertion_compact H ha (C := C) hC
  refine ⟨C,B,S,F,hmap.binaryMap,output_injective hmap,?_,?_,?_⟩
  · intro b f hbf i hi j hj
    obtain ⟨n,hn,rfl⟩ := (hg.belongs_embed_iff H.order i w).mp hi
    exact hmap.lower hbf hi _ _ ((hg.embed_graph H.order a n n).mpr (hid n hn)) hj
  · intro Z hZ
    obtain ⟨z,hz,_,_,f,hf,hdom⟩ := ins Z (fun q hq => hZ q ⟨hq.1,hq.2.2⟩)
    obtain ⟨b,hbf⟩ := (hK f).mp hf
    exact ⟨z,hz,b,f,hbf,hdom⟩
  · exact fun T hT => bound_tree hg H hy hmap hT

/-- Theorem 1.5 in generic semantics. Pω is the power set of omega.
This statement uses ZFC alone. No countability is imposed on the ground. -/
theorem theorem_1_5 {Pω : M} (hw : omegaSet w) (hP : powerSet Pω w) :
    ∃ A d X D R a : M, ∃ H : groundLabelOrder w A d X D R,
      forcingOrder D R X ∧ groundProper D R w ∧ embeds D Pω ∧ groundLaver D R w ∧
      functionGraph a w w ∧ (∀ i, belongs i w → graphAt a i i) ∧
      ∀ G (hg : GroundGeneric D R G), FirstMap hg H a := by
  obtain ⟨A,d,X,D,R,H,ho⟩ := ground_label_order hw
  obtain ⟨a,ha,hid⟩ := ground_definable_function w w (sameF 0 1) (default : Fin 0 → M)
    Eq (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨_,rfl,fun _ he => he.symm⟩)
    (fun _ hx _ he => he ▸ hx)
  have hi (i : M) (hi : belongs i w) := (hid i hi i).mpr rfl
  exact ⟨A,d,X,D,R,a,H,ho,H.proper,H.small hP (embeds.refl Pω),H.laver,ha,hi,
    fun _ hg => first_map hg H ha hi⟩

end Michael.Internal.Article
