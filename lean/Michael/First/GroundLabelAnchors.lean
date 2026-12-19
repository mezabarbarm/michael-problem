module

public import Michael.First.GroundLabelPassAnalytic
public import Michael.First.GroundLabelLaverFusion

/-!
# Accumulation points of colors at unbounded blocks

Each good block has a distinguished sequence of colors. It is approached
by extensions with an arbitrarily large digit at its splitting coordinate.
The approximation can be passed to the distinguished color of the child.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelTint (w X R p T C b k j y : M) : Prop :=
  ∃ x z a, groundLabelCore w X R p T b x z ∧ graphAt x k a ∧ belongs j a ∧ graphAt C z y

def groundLabelTintF (w X R p T C b k j y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (exQ (groundLabelCoreF (l3 w) (l3 X) (l3 R) (l3 p) (l3 T) (l3 b) (Fin.last
    n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓ (graphAtF (Fin.last n).castSucc.castSucc (l3
    k) (Fin.last (n+2)) ⊓ (belongsF (l3 j) (Fin.last (n+2)) ⊓ graphAtF (l3 C) (Fin.last
    (n+1)).castSucc (l3 y))))))

theorem realize_groundLabelTint (w X R p T C b k j y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTintF w X R p T C b k j y).Realize env vec ↔ groundLabelTint (vec w) (vec X) (vec
      R) (vec p) (vec T) (vec C) (vec b) (vec k) (vec j) (vec y) := by
  simp only [groundLabelTintF, groundLabelTint, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelCore, realize_graphAt, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelAnchor (w X R p T B C b k y : M) : Prop :=
  belongs k w ∧ (∀ m, groundLabelBlock w b m → isSubset m k) ∧ functionGraph y w B ∧ ∀ m j,
    belongs m w → belongs j w → ∃ v, groundLabelTint w X R p T C b k j v ∧ samePrefix y v m

def groundLabelAnchorF (w X R p T B C b k y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  belongsF k w ⊓ (allQ (impQ (groundLabelBlockF w.castSucc b.castSucc (Fin.last n)) (isSubsetF
    (Fin.last n) k.castSucc)) ⊓ (functionGraphF y w B ⊓ allQ (allQ (impQ (belongsF (Fin.last
    n).castSucc w.castSucc.castSucc) (impQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc) (exQ
    (groundLabelTintF (l3 w) (l3 X) (l3 R) (l3 p) (l3 T) (l3 C) (l3 b) (l3 k) (Fin.last
    (n+1)).castSucc (Fin.last (n+2)) ⊓ samePrefixF (l3 y) (Fin.last (n+2)) (Fin.last
    n).castSucc.castSucc)))))))

theorem realize_groundLabelAnchor (w X R p T B C b k y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelAnchorF w X R p T B C b k y).Realize env vec ↔ groundLabelAnchor (vec w) (vec X)
      (vec R) (vec p) (vec T) (vec B) (vec C) (vec b) (vec k) (vec y) := by
  simp only [groundLabelAnchorF, groundLabelAnchor, allQ, impQ, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_belongs, realize_groundLabelBlock, realize_isSubset, realize_functionGraph,
    realize_groundLabelTint, realize_samePrefix, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelAnchorRow (w X R p T B C b a : M) : Prop :=
  ∃ k y, pairCode a k y ∧ groundLabelAnchor w X R p T B C b k y

def groundLabelAnchorRowF (w X R p T B C b a : Fin n) : Code n :=
  exQ (exQ (pairCodeF a.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
    groundLabelAnchorF w.castSucc.castSucc X.castSucc.castSucc R.castSucc.castSucc
    p.castSucc.castSucc T.castSucc.castSucc B.castSucc.castSucc C.castSucc.castSucc
    b.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))

theorem realize_groundLabelAnchorRow (w X R p T B C b a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelAnchorRowF w X R p T B C b a).Realize env vec ↔ groundLabelAnchorRow (vec w) (vec
      X) (vec R) (vec p) (vec T) (vec B) (vec C) (vec b) (vec a) := by
  simp only [groundLabelAnchorRowF, groundLabelAnchorRow, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_groundLabelAnchor, Fin.snoc_last,
    Fin.snoc_castSucc]

structure groundLabelPaint (w X R p B C : M) : Prop where
  read : ∀ x z, belongs x X → belongs z X → atomLookup R p x z → ∃ y, graphAt C z y
  typed : ∀ z y, graphAt C z y → functionGraph y w B
  finite : ∀ i, belongs i w → ∃ V, groundFinite V w ∧
    ∀ x z y a, belongs x X → belongs z X → atomLookup R p x z → graphAt C z y →
      graphAt y i a → belongs a V
  modulus : ∀ m, belongs m w → ∃ k, belongs k w ∧ ∀ z z' y y',
    samePrefix z z' k → graphAt C z y → graphAt C z' y' → samePrefix y y' m

structure groundLabelAnchors (w X R p T B C U A : M) : Prop where
  omega : omegaSet w
  baire : groundFunctions X w w
  blocks : groundLabelBlocks w T
  paint : groundLabelPaint w X R p B C
  wide : ∀ b, belongs b U ↔ belongs b T ∧ groundLabelWide w X R p b
  graph : functionOn A U
  anchor : ∀ b k y, atomLookup A b k y → groundLabelAnchor w X R p T B C b k y
  read : ∀ b, belongs b U → ∃ k y, atomLookup A b k y

variable [M ⊨ ZFC.theory] {w X R p T B C U A b k y m j z x : M}

theorem groundLabelWide.anchor (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hC : groundLabelPaint w X R p B C)
    (hb : belongs b T) (h : groundLabelWide w X R p b) :
    ∃ a, groundLabelAnchorRow w X R p T B C b a := by
  obtain ⟨m,hm,hm'⟩ := (hT b).mp hb
  obtain ⟨k,hk,hmk,hjump⟩ := h.split hw hX hT hb hm
  obtain ⟨F,hF,he⟩ := ground_uniformize w
    (groundLabelTintF 0 1 2 3 4 5 6 7 8 9) ![w,X,R,p,T,C,b,k] (by
      intro j hj
      obtain ⟨x,z,a,hxz,ha,hja⟩ := hjump j hj
      obtain ⟨y,hy⟩ := hC.read _ _ hxz.1.1 hxz.1.2.1 hxz.1.2.2.1
      simp only [realize_groundLabelTint]
      exact ⟨y,x,z,a,hxz,ha,hja,hy⟩)
  simp only [realize_groundLabelTint] at he
  change ∀ j y, graphAt F j y → groundLabelTint w X R p T C b k j y at he
  obtain ⟨y,hy,hy'⟩ := ground_cluster hw hF (B := B)
    (by
      intro j y hj
      obtain ⟨_,_,_,_,_,_,hc⟩ := he _ _ hj
      exact hC.typed _ _ hc)
    (by
      intro i hi
      obtain ⟨V,hV,hv⟩ := hC.finite i hi
      refine ⟨V,hV,?_⟩
      rintro j a ⟨v,hv',ha⟩
      obtain ⟨x,z,_,hxz,_,_,hc⟩ := he _ _ hv'
      exact hv x z v a hxz.1.1 hxz.1.2.1 hxz.1.2.2.1 hc ha)
  obtain ⟨a,ha⟩ := pairCode_exists k y
  refine ⟨a,k,y,ha,hk,fun _ h => hm'.unique h ▸ hmk,hy,?_⟩
  intro i j hi hj
  obtain ⟨n,hn,hin,hjn⟩ := hw.bound_step hi hj
  obtain ⟨l,v,hl,hnl,hagree⟩ := hy' n hn
  obtain ⟨x,z,d,hc,hd,hld,hv⟩ := he _ _ hl
  have hdw := ((hX _).mp hc.1.1).value hk hd
  have hjl := (hw.member_ordinal (hF.domain hl)).1 _ hnl _ hjn
  exact ⟨v,⟨x,z,d,hc,hd,(hw.member_ordinal hdw).1 _ hld _ hjl,hv⟩,
    fun u hu => hagree _ (hin _ hu)⟩

theorem ground_label_anchors (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hC : groundLabelPaint w X R p B C) :
    ∃ U A, groundLabelAnchors w X R p T B C U A := by
  obtain ⟨U,hU⟩ := ground_separate T (groundLabelWideF 0 1 2 3 4) ![w,X,R,p]
  simp only [realize_groundLabelWide] at hU
  change ∀ b, belongs b U ↔ belongs b T ∧ groundLabelWide w X R p b at hU
  obtain ⟨A,hA,he⟩ := ground_uniformize U
    (groundLabelAnchorRowF 0 1 2 3 4 5 6 7 8) ![w,X,R,p,T,B,C] (by
      intro b hb
      obtain ⟨hb',hw'⟩ := (hU _).mp hb
      simp only [realize_groundLabelAnchorRow]
      exact hw'.anchor hw hX hT hC hb')
  simp only [realize_groundLabelAnchorRow] at he
  change ∀ b a, graphAt A b a → groundLabelAnchorRow w X R p T B C b a at he
  refine ⟨U,A,hw,hX,hT,hC,hU,hA,?_,?_⟩
  · rintro b k y ⟨a,ha,ha'⟩
    obtain ⟨_,_,ha'',h⟩ := he _ _ ha'
    obtain ⟨rfl,rfl⟩ := ha.inj ha''
    exact h
  · intro b hb
    obtain ⟨a,ha,_⟩ := hA.entry hb
    obtain ⟨k,y,ha',_⟩ := he _ _ ha
    exact ⟨k,y,a,ha',ha⟩

theorem groundLabelAnchors.fixed (H : groundLabelAnchors w X R p T B C U A)
    (ha : atomLookup A b k y) (hm : belongs m w) {l n v : M}
    (hn : belongs n w) (hl : groundLabelBlock w b l) (hnl : isSubset n l)
    (hmod : ∀ z z' y y', samePrefix z z' n → graphAt C z y → graphAt C z' y' → samePrefix y y' m)
    (hx : belongs x X) (hz : belongs z X) (hb : groundLabelCell b x z)
    (hv : graphAt C z v) : samePrefix y v m := by
  obtain ⟨u,⟨x',z',_,hc,_,_,hu⟩,he⟩ := (H.anchor _ _ _ ha).2.2.2 m n hm hn
  have hag := (hc.1.2.2.2.agree H.baire hl hc.1.1 hc.1.2.1 hx hz hb).2
  exact he.trans (hmod _ _ _ _ (fun i hi => hag _ (hnl _ hi)) hu hv)

theorem groundLabelAnchors.advance (H : groundLabelAnchors w X R p T B C U A)
    (ha : atomLookup A b k y) (hm : belongs m w) (hj : belongs j w) :
    ∃ t l v, belongs t U ∧ atomLookup A t l v ∧ groundLabelJump w X b t k j ∧ samePrefix y v m := by
  have hw := H.omega
  have hak := H.anchor b k y ha
  obtain ⟨a,_,ha'⟩ := ha
  have hb := ((H.wide b).mp (H.graph.domain ha')).1
  obtain ⟨i,_,hi⟩ := (H.blocks b).mp hb
  obtain ⟨n,hn,hmod⟩ := H.paint.modulus m hm
  obtain ⟨L,hL,hnL,hkL⟩ := hw.bound_step hn hak.1
  obtain ⟨u,⟨x,z,d,hc,hd,hjd,hu⟩,he⟩ := hak.2.2.2 m j hm hj
  obtain ⟨t,ht,hwide,hl,hcell,hjump⟩ :=
    hc.jump hw H.baire H.blocks hi (hak.2.1 _ hi) hL hkL hd hjd
  have htU := (H.wide t).mpr ⟨ht,hwide⟩
  obtain ⟨l,v,hv⟩ := H.read _ htU
  exact ⟨t,l,v,htU,hv,hjump,he.trans
    (H.fixed hv hm hn hl hnL hmod hc.1.1 hc.1.2.1 hcell hu).symm⟩

end Michael.Internal
