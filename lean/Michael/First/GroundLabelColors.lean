module

public import Michael.First.GroundLabelThin

/-!
# Coding products of finite alphabets by Baire functions

The alphabet is allowed to vary from coordinate to coordinate. Each
row is decoded separately and therefore preserves prefixes exactly.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelWord (w B E y : M) : Prop :=
  functionGraph y w B ∧ ∀ i a V, graphAt y i a → graphAt E i V → belongs a V

def groundLabelWordF (w B E y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  functionGraphF y w B ⊓ allQ (allQ (allQ (impQ (graphAtF (l3 y) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc) (impQ (graphAtF (l3 E) (Fin.last n).castSucc.castSucc (Fin.last
    (n+2))) (belongsF (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundLabelWord (w B E y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWordF w B E y).Realize env vec ↔ groundLabelWord (vec w) (vec B) (vec E) (vec y)
      := by
  simp only [groundLabelWordF, groundLabelWord, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_functionGraph,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelDecode (H z i a : M) : Prop :=
  ∃ h b, graphAt H i h ∧ graphAt z i b ∧ graphAt h b a

def groundLabelDecodeF (H z i a : Fin n) : Code n :=
  exQ (exQ (graphAtF H.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF
    z.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)) ⊓ graphAtF (Fin.last n).castSucc
    (Fin.last (n+1)) a.castSucc.castSucc)))

theorem realize_groundLabelDecode (H z i a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelDecodeF H z i a).Realize env vec ↔ groundLabelDecode (vec H) (vec z) (vec i) (vec
      a) := by
  simp only [groundLabelDecodeF, groundLabelDecode, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelDecoded (w B E H z y : M) : Prop :=
  groundLabelWord w B E y ∧ ∀ i a, graphAt y i a → groundLabelDecode H z i a

def groundLabelDecodedF (w B E H z y : Fin n) : Code n :=
  groundLabelWordF w B E y ⊓ allQ (allQ (impQ (graphAtF y.castSucc.castSucc (Fin.last n).castSucc
    (Fin.last (n+1))) (groundLabelDecodeF H.castSucc.castSucc z.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1)))))

theorem realize_groundLabelDecoded (w B E H z y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelDecodedF w B E H z y).Realize env vec ↔ groundLabelDecoded (vec w) (vec B) (vec E)
      (vec H) (vec z) (vec y) := by
  simp only [groundLabelDecodedF, groundLabelDecoded, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelWord,
    realize_graphAt, realize_groundLabelDecode, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelAlphabet (w B E : M) : Prop :=
  functionOn E w ∧ ∀ i V, graphAt E i V →
    isSubset V B ∧ groundFinite V w ∧ ∃ a, belongs a V

structure groundLabelColors (w X B E C : M) : Prop where
  alphabet : groundLabelAlphabet w B E
  graph : functionOn C X
  word : ∀ z y, graphAt C z y → groundLabelWord w B E y
  onto : ∀ y, groundLabelWord w B E y → ∃ z, belongs z X ∧ graphAt C z y
  same : ∀ z z' y y' m, samePrefix z z' m → graphAt C z y → graphAt C z' y' → samePrefix y y' m

variable [M ⊨ ZFC.theory] {w X B E C H z y i a b R p : M}

theorem groundLabelDecode.single (hh : functionOn H w)
    (ht : ∀ i h, graphAt H i h → functionOn h w) (hz : functionGraph z w w)
    (ha : groundLabelDecode H z i a) (hb : groundLabelDecode H z i b) : a = b := by
  obtain ⟨h,u,hh',hu,ha⟩ := ha
  obtain ⟨_,_,hh'',hv,hb⟩ := hb
  obtain rfl := hh.single hh' hh''
  obtain rfl := hz.single (hh.domain hh') hu hv
  exact (ht _ _ hh').single ha hb

theorem groundLabelAlphabet.colors (hw : omegaSet w) (hX : groundFunctions X w w)
    (hE : groundLabelAlphabet w B E) : ∃ C, groundLabelColors w X B E C := by
  obtain ⟨H,hH,he⟩ := ground_uniformize w
    (exQ (graphAtF 0 2 4 ⊓ surjectiveGraphF 3 1 4)) ![E,w] (by
      intro i hi
      obtain ⟨V,hV,_⟩ := hE.1.entry hi
      obtain ⟨_,hfin,a,ha⟩ := hE.2 _ _ hV
      obtain ⟨h,hh⟩ := (hfin.countable hw).surjection ha
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_surjectiveGraph]
      exact ⟨h,V,hV,hh⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_surjectiveGraph] at he
  change ∀ i h, graphAt H i h → ∃ V, graphAt E i V ∧ surjectiveGraph h w V at he
  have ht (i h : M) (hih : graphAt H i h) : functionOn h w := by
    obtain ⟨V,_,hh⟩ := he _ _ hih
    exact ⟨V,hh.1⟩
  obtain ⟨C,hC,hdec⟩ := ground_uniformize X
    (groundLabelDecodedF 0 1 2 3 4 5) ![w,B,E,H] (by
      intro z hzX
      have hz := (hX z).mp hzX
      obtain ⟨y,hy,hy'⟩ := ground_uniformize w
        (groundLabelDecodeF 0 1 2 3) ![H,z] (by
          intro i hi
          obtain ⟨b,hb,hb',_⟩ := hz.2 i hi
          obtain ⟨h,hh,_⟩ := hH.entry hi
          obtain ⟨a,ha,_⟩ := (ht _ _ hh).entry hb
          simp only [realize_groundLabelDecode]
          exact ⟨a,h,b,hh,hb',ha⟩)
      simp only [realize_groundLabelDecode] at hy'
      change ∀ i a, graphAt y i a → groundLabelDecode H z i a at hy'
      have bound (i a V : M) (ha : graphAt y i a) (hV : graphAt E i V) : belongs a V := by
        obtain ⟨h,b,hh,hb,ha'⟩ := hy' i a ha
        obtain ⟨_,hV',hs⟩ := he _ _ hh
        obtain rfl := hE.1.single hV hV'
        exact hs.1.value (hz.value (hy.domain ha) hb) ha'
      simp only [realize_groundLabelDecoded]
      refine ⟨y,⟨hy.bounded_by ?_,bound⟩,hy'⟩
      intro i a ha
      obtain ⟨V,hV,_⟩ := hE.1.entry (hy.domain ha)
      exact (hE.2 _ _ hV).1 _ (bound _ _ _ ha hV))
  simp only [realize_groundLabelDecoded] at hdec
  change ∀ z y, graphAt C z y → groundLabelDecoded w B E H z y at hdec
  have reads (z y : M) (hzy : graphAt C z y) (i : M) (hi : belongs i w) (a : M) :
      graphAt y i a ↔ groundLabelDecode H z i a := by
    obtain ⟨a',_,ha',_⟩ := (hdec _ _ hzy).1.1.2 i hi
    exact ⟨(hdec _ _ hzy).2 _ _,fun h =>
      groundLabelDecode.single hH ht ((hX _).mp (hC.domain hzy))
        ((hdec _ _ hzy).2 _ _ ha') h ▸ ha'⟩
  refine ⟨C,hE,hC,fun _ _ h => (hdec _ _ h).1,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := ground_uniformize w
      (belongsF 4 0 ⊓ exQ (exQ (graphAtF 1 3 5 ⊓ (graphAtF 2 3 6 ⊓ graphAtF 5 4 6))))
      ![w,H,y] (by
        intro i hi
        obtain ⟨h,hh,_⟩ := hH.entry hi
        obtain ⟨V,hV,hs⟩ := he _ _ hh
        obtain ⟨a,_,ha,_⟩ := hy.1.2 i hi
        obtain ⟨b,hb,hb'⟩ := hs.2 a (hy.2 _ _ _ ha hV)
        simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
          realize_belongs,realize_graphAt]
        exact ⟨b,hb,h,a,hh,ha,hb'⟩)
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt] at hz'
    change ∀ i b, graphAt z i b → belongs b w ∧ ∃ h a,
      graphAt H i h ∧ graphAt y i a ∧ graphAt h b a at hz'
    have hzX := (hX _).mpr (hz.bounded_by fun _ _ h => (hz' _ _ h).1)
    obtain ⟨y',hy',_⟩ := hC.entry hzX
    have heq : y = y' := by
      have fy : functionOn y w := ⟨B,hy.1⟩
      have fy' : functionOn y' w := ⟨B,(hdec _ _ hy').1.1⟩
      apply fy.ext fy'
      intro i hi a
      obtain ⟨b,hb,_⟩ := hz.entry hi
      obtain ⟨_,h,a',hh,ha,ha'⟩ := hz' _ _ hb
      have ht' := (reads z y' hy' i hi a').mpr ⟨h,b,hh,hb,ha'⟩
      exact ⟨fun h => fy.single ha h ▸ ht',fun h => fy'.single ht' h ▸ ha⟩
    exact ⟨z,hzX,heq.symm ▸ hy'⟩
  · intro z z' y y' m hs hy hy' i hi a
    by_cases hiw : belongs i w
    · rw [reads _ _ hy _ hiw,reads _ _ hy' _ hiw]
      exact ⟨fun ⟨h,b,hh,hb,ha⟩ => ⟨h,b,hh,(hs i hi b).mp hb,ha⟩,
        fun ⟨h,b,hh,hb,ha⟩ => ⟨h,b,hh,(hs i hi b).mpr hb,ha⟩⟩
    · exact ⟨fun h => (hiw (functionOn.domain (f := y) (A := w)
        ⟨B,(hdec _ _ hy).1.1⟩ h)).elim,fun h => (hiw (functionOn.domain (f := y') (A := w)
        ⟨B,(hdec _ _ hy').1.1⟩ h)).elim⟩

omit [M ⊨ ZFC.theory] in
theorem groundLabelColors.paint (h : groundLabelColors w X B E C) (R p : M) :
    groundLabelPaint w X R p B C := by
  refine ⟨?_,fun z y hy => (h.word z y hy).1,?_,fun m hm => ⟨m,hm,fun _ _ _ _ => h.same _ _ _ _ m⟩⟩
  · intro _ z _ hz _
    obtain ⟨y,hy,_⟩ := h.graph.entry hz
    exact ⟨y,hy⟩
  · intro i hi
    obtain ⟨V,hV,_⟩ := h.alphabet.1.entry hi
    exact ⟨V,(h.alphabet.2 _ _ hV).2.1,fun _ _ _ _ _ _ _ hy ha =>
      (h.word _ _ hy).2 _ _ _ ha hV⟩

end Michael.Internal
