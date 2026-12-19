module

public import Michael.First.GroundLabelCertificate

/-!
# Following internal successors and comparing the visited blocks

A total graph on a set generates an internal orbit indexed by all
natural numbers of the model. Applied to a splitting certificate,
every later position extends each earlier one.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundOrbitStep (F b i g y : M) : Prop :=
  (isEmptySet i → y = b) ∧ ∀ j, isSuccessor j i → ∀ x, graphAt g j x → graphAt F x y

def groundOrbitStepF (F b i g y : Fin n) : Code n :=
  impQ (isEmptySetF i) (sameF y b) ⊓ allQ (impQ (isSuccessorF (Fin.last n) i.castSucc) (allQ (impQ
    (graphAtF g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (graphAtF
    F.castSucc.castSucc (Fin.last (n+1)) y.castSucc.castSucc))))

theorem realize_groundOrbitStep (F b i g y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundOrbitStepF F b i g y).Realize env vec ↔ groundOrbitStep (vec F) (vec b) (vec i) (vec g)
      (vec y) := by
  simp only [groundOrbitStepF, groundOrbitStep, impQ, allQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_isEmptySet, realize_same,
    realize_isSuccessor, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelGrows (w b c : M) : Prop :=
  groundLabelExtends b c ∧ ∀ m l, groundLabelBlock w b m → groundLabelBlock w c l → belongs m l

def groundLabelGrowsF (w b c : Fin n) : Code n :=
  groundLabelExtendsF b c ⊓ allQ (allQ (impQ (groundLabelBlockF w.castSucc.castSucc
    b.castSucc.castSucc (Fin.last n).castSucc) (impQ (groundLabelBlockF w.castSucc.castSucc
    c.castSucc.castSucc (Fin.last (n+1))) (belongsF (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundLabelGrows (w b c : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelGrowsF w b c).Realize env vec ↔ groundLabelGrows (vec w) (vec b) (vec c) := by
  simp only [groundLabelGrowsF, groundLabelGrows, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelExtends,
    realize_groundLabelBlock, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelChainAt (w g i : M) : Prop :=
  ∀ b, graphAt g i b → (∀ m, groundLabelBlock w b m → isSubset i m) ∧ ∀ j c, belongs j i → graphAt
    g j c → groundLabelExtends c b

def groundLabelChainAtF (w g i : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (graphAtF g.castSucc i.castSucc (Fin.last n)) ((allQ (impQ (groundLabelBlockF
    w.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (isSubsetF i.castSucc.castSucc
    (Fin.last (n+1)))) ⊓ allQ (allQ (impQ (belongsF (Fin.last (n+1)).castSucc (l3 i)) (impQ
    (graphAtF (l3 g) (Fin.last (n+1)).castSucc (Fin.last (n+2))) (groundLabelExtendsF (Fin.last
    (n+2)) (Fin.last n).castSucc.castSucc)))))))

theorem realize_groundLabelChainAt (w g i : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelChainAtF w g i).Realize env vec ↔ groundLabelChainAt (vec w) (vec g) (vec i) := by
  simp only [groundLabelChainAtF, groundLabelChainAt, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_graphAt,
    realize_groundLabelBlock, realize_isSubset, realize_belongs, realize_groundLabelExtends,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelGain (w X f b c : M) : Prop :=
  ∃ m k j, groundLabelBlock w b m ∧ belongs k w ∧ isSubset m k ∧ graphAt f k j ∧ groundLabelJump w
    X b c k j

def groundLabelGainF (w X f b c : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (exQ (groundLabelBlockF (l3 w) (l3 b) (Fin.last n).castSucc.castSucc ⊓ (belongsF
    (Fin.last (n+1)).castSucc (l3 w) ⊓ (isSubsetF (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc ⊓ (graphAtF (l3 f) (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓
    groundLabelJumpF (l3 w) (l3 X) (l3 b) (l3 c) (Fin.last (n+1)).castSucc (Fin.last (n+2))))))))

theorem realize_groundLabelGain (w X f b c : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelGainF w X f b c).Realize env vec ↔ groundLabelGain (vec w) (vec X) (vec f) (vec b)
      (vec c) := by
  simp only [groundLabelGainF, groundLabelGain, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelBlock, realize_belongs, realize_isSubset,
    realize_graphAt, realize_groundLabelJump, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X R p T U F f g b c k m i j : M}

theorem ground_orbit (hw : omegaSet w) (hb : belongs b U) (hF : functionGraph F U U) :
    ∃ g, functionGraph g w U ∧ (∀ e, isEmptySet e → graphAt g e b) ∧
      ∀ i j x y, isSuccessor i j → graphAt g i x → graphAt g j y → graphAt F x y := by
  let φ : Code 5 := groundOrbitStepF 0 1 2 3 4
  have eq (i h y : M) : groundStep φ ![F,b] i h y ↔ groundOrbitStep F b i h y :=
    realize_groundOrbitStep _ _ _ _ _ _ _
  obtain ⟨g,hg,_⟩ := ground_bounded_recursion w U hw.transitive φ ![F,b] (by
    intro i hi h hh
    simp only [eq]
    rcases hw.zero_or_successor hi with he | ⟨j,hj,hji⟩
    · refine ⟨b,⟨hb,fun _ => rfl,?_⟩,fun _ h => h.2.1 he⟩
      intro j hj
      exact (he j ((hj j).mpr (.inr rfl))).elim
    have hji' := (hji j).mpr (.inr rfl)
    obtain ⟨x,hx,hx',_⟩ := hh.2 j hji'
    obtain ⟨y,hy,hy',hu⟩ := hF.2 x hx
    refine ⟨y,⟨hy,fun he => (he _ hji').elim,?_⟩,fun _ h => hu _ (h.2.2 j hji x hx')⟩
    intro k hk z hz
    have hkw := hw.transitive i hi k ((hk k).mpr (.inr rfl))
    obtain rfl := hji.injective (hw.member_ordinal hj) (hw.member_ordinal hkw) hk
    obtain rfl := hh.single hji' hx' hz
    exact hy')
  refine ⟨g,hg.1,?_,?_⟩
  · intro e he
    obtain ⟨e',he',he0⟩ := hw.1.1
    obtain rfl := he.unique he0
    obtain ⟨y,_,hy,_⟩ := hg.1.2 _ he'
    obtain ⟨h,_,_,hstep⟩ := hg.2 _ _ hy
    exact ((eq _ _ _).mp hstep).1 he ▸ hy
  · intro i j x y hi hx hy
    obtain ⟨h,hh,hg',hstep⟩ := hg.2 _ _ hy
    have hr : groundRestriction h g j := ⟨⟨U,hh⟩,hg'⟩
    exact ((eq _ _ _).mp hstep).2 i hi _ ((hr.at_iff ⟨U,hg.1⟩
      ((hi i).mpr (.inr rfl)) x).mpr hx)

theorem groundLabelGain.grows (hw : omegaSet w) (h : groundLabelGain w X f b c)
    (ht : groundLabelBlocks w T) (hb : belongs b T) (hc : belongs c T) : groundLabelGrows w b c := by
  obtain ⟨m,k,_,hm,_,hmk,_,hj⟩ := h
  refine ⟨hj.1,?_⟩
  intro m' l hm' hl
  obtain rfl := hm.unique hm'
  obtain ⟨_,hlw,hl'⟩ := (ht _).mp hc
  obtain rfl := hl.unique hl'
  have hkl := hj.2.1 _ hl
  have hmw := hw.transitive _ hlw _ hkl
  obtain ⟨_,hmw',hm'⟩ := (ht _).mp hb
  obtain rfl := hm.unique hm'
  rcases ground_ordinal_compare (hw.member_ordinal hmw')
      (hw.member_ordinal hmw) with hlt | rfl | hgt
  · exact (hw.member_ordinal hlw).1 _ hkl _ hlt
  · exact hkl
  · exact (ground_not_self _ (hmk _ hgt)).elim

theorem ground_label_chain (hw : omegaSet w) (hT : groundLabelBlocks w T)
    (hg : functionGraph g w T)
    (hs : ∀ i j x y, isSuccessor i j → graphAt g i x → graphAt g j y → groundLabelGrows w x y)
    (hi : belongs i w) : groundLabelChainAt w g i := by
  have ind := ground_omega_induction hw (groundLabelChainAtF 0 1 2) ![w,g]
  simp only [realize_groundLabelChainAt] at ind
  apply ind _ _ i hi
  · intro e he b _
    exact ⟨fun _ _ x hx => (he _ hx).elim,fun j _ hj => (he j hj).elim⟩
  · intro j hj ih k hjk b hb
    obtain ⟨c,hc,hc',_⟩ := hg.2 _ hj
    obtain ⟨m,_,hm⟩ := (hT _).mp hc
    obtain ⟨hsub,hprev⟩ := ih c hc'
    obtain ⟨he,hgt⟩ := hs _ _ _ _ hjk hc' hb
    constructor
    · intro l hl x hx
      have hml := hgt _ _ hm hl
      have hkw := functionOn.domain (f := g) (A := w) ⟨T,hg⟩ hb
      obtain ⟨_,hlw,hl'⟩ := (hT _).mp (hg.value hkw hb)
      obtain rfl := hl.unique hl'
      rcases (hjk _).mp hx with hx | rfl
      · exact (hw.member_ordinal hlw).1 _ hml _ (hsub _ hm _ hx)
      · have hmw := hw.transitive _ hlw _ hml
        rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hmw)
            with hlt | rfl | hgt'
        · exact (hw.member_ordinal hlw).1 _ hml _ hlt
        · exact hml
        · exact (ground_not_self _ (hsub _ hm _ hgt')).elim
    · intro a z ha hz
      rcases (hjk _).mp ha with ha | rfl
      · exact fun x y h => hprev a z ha hz x y (he x y h)
      · obtain rfl := hg.single hj hc' hz
        exact he

theorem groundLabelCertificate.chain (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (h : groundLabelCertificate w X R p T U)
    (hf : belongs f X) :
    ∃ g, functionGraph g w U ∧ (∀ i, belongs i w → groundLabelChainAt w g i) ∧
      ∀ i j x y, isSuccessor i j → graphAt g i x → graphAt g j y → groundLabelGain w X f x y := by
  obtain ⟨F,hF,he⟩ := ground_uniformize U
    (belongsF 5 0 ⊓ groundLabelGainF 1 2 3 4 5) ![U,w,X,f] (by
      intro b hb
      obtain ⟨m,_,hm⟩ := (hT _).mp (h.1 _ hb)
      obtain ⟨k,hk,hmk,hj⟩ := (h.2.2 _ hb).2 m hm
      obtain ⟨j,hjw,hj',_⟩ := ((hX f).mp hf).2 k hk
      obtain ⟨c,hc,hc'⟩ := hj j hjw
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelGain]
      exact ⟨c,hc,m,k,j,hm,hk,hmk,hj',hc'⟩)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelGain] at he
  obtain ⟨b,hb⟩ := h.2.1
  obtain ⟨g,hg,_,horb⟩ := ground_orbit hw hb
    (show functionGraph F U U from hF.bounded_by fun _ _ h' => (he _ _ h').1)
  have hgain (i j x y : M) (hij : isSuccessor i j) (hx : graphAt g i x)
      (hy : graphAt g j y) : groundLabelGain w X f x y := (he _ _ (horb i j x y hij hx hy)).2
  have hfun := hg.widen h.1
  refine ⟨g,hg,fun _ hi => ground_label_chain hw hT hfun ?_ hi,hgain⟩
  intro i j x y hij hx hy
  have ht : functionOn g w := ⟨T,hfun⟩
  exact (hgain i j x y hij hx hy).grows hw hT (hfun.value (ht.domain hx) hx)
    (hfun.value (ht.domain hy) hy)

end Michael.Internal
