module

public import Michael.First.GroundInsertionRealizeParity

/-! # Internal branch coding by parity and address

For b in the binary product, the i-th output is
2 max(a(i), y(d(b restricted to i+1))) + b(i).
Thus the branch can be recovered from the output and the same finite
words control both the output and the insertion inequalities.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundOutputDigit (L d a y b i t : M) : Prop :=
  ∃ s k p q u, groundWordAt b i s ∧ graphAt d s k ∧ graphAt a i p ∧
    graphAt y k q ∧ graphAt b i u ∧ groundEmit L p q u t

def groundOutputDigitF (L d a y b i t : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc
  let s := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let k := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let p := (Fin.last (n+2)).castSucc.castSucc
  let q := (Fin.last (n+3)).castSucc
  let u := Fin.last (n+4)
  exQ (exQ (exQ (exQ (exQ (groundWordAtF (l b) (l i) s ⊓
    (graphAtF (l d) s k ⊓ (graphAtF (l a) (l i) p ⊓
    (graphAtF (l y) k q ⊓ (graphAtF (l b) (l i) u ⊓ groundEmitF (l L) p q u (l t))))))))))

theorem realize_groundOutputDigit (L d a y b i t : Fin n) (env : Empty → M) (v : Fin n → M) :
    (groundOutputDigitF L d a y b i t).Realize env v ↔
      groundOutputDigit (v L) (v d) (v a) (v y) (v b) (v i) (v t) := by
  simp only [groundOutputDigitF,groundOutputDigit,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundWordAt,realize_graphAt,
    realize_groundEmit,Fin.snoc_last,Fin.snoc_castSucc]

structure groundLabelCoding (w A B d X L a y : M) : Prop where
  space : groundLabelSpace w A d X
  binary : ∃ e o, isEmptySet e ∧ isSuccessor e o ∧ doubleton B e o
  words : groundSequences A B w
  double : groundDoubling w L
  parameter : functionGraph a w w
  label : functionGraph y w w

structure groundOutputMap (w A B d X L a y S F : M) : Prop where
  coding : groundLabelCoding w A B d X L a y
  binaryMap : groundBinaryMap w B S X F
  digit : ∀ b f, graphAt F b f → ∀ i t, graphAt f i t → groundOutputDigit L d a y b i t

variable [M ⊨ ZFC.theory] {w A B d X L a y S F b c i m t t' f g z N : M}

theorem groundOutputDigit.agree (H : groundLabelCoding w A B d X L a y)
    (hb : functionGraph b w B) (h : groundOutputDigit L d a y b i t)
    (h' : groundOutputDigit L d a y c i t') (hw : belongs m w) (hi : belongs i m)
    (hp : samePrefix b c m) : t = t' := by
  obtain ⟨s,k,p,q,u,⟨j,hj,hs⟩,hsk,ha,hy,hu,he⟩ := h
  obtain ⟨s',k',p',q',u',⟨j',hj',hs'⟩,hsk',ha',hy',hu',he'⟩ := h'
  obtain rfl := hj.unique hj'
  have hiw := H.space.1.transitive m hw i hi
  have hsm : isSubset j m := by
    intro v hv
    rcases (hj v).mp hv with hv | rfl
    · exact (H.space.1.member_ordinal hw).1 _ hi _ hv
    · exact hi
  have hsb : isSubset s' b := by
    intro p hp'
    obtain ⟨_,hsf⟩ := hs'.1
    obtain ⟨v,hv,x,_,hpair⟩ := hsf.1 p hp'
    exact (graphAt_iff hpair b).mp ((hp v (hsm v hv) x).mpr ⟨p,hs'.2 p hp',hpair⟩)
  obtain rfl := hs.unique ⟨_,hb⟩ ⟨hs'.1,hsb⟩
  obtain rfl := H.space.indexDomain.single hsk hsk'
  obtain rfl := H.parameter.single hiw ha ha'
  obtain rfl := (show functionOn y w from ⟨_,H.label⟩).single hy hy'
  obtain rfl := hb.single hiw hu ((hp i hi u').mpr hu')
  exact he.unique H.double he'

theorem groundLabelCoding.output (H : groundLabelCoding w A B d X L a y)
    (hb : functionGraph b w B) :
    ∃ f, functionGraph f w w ∧ ∀ i t, graphAt f i t → groundOutputDigit L d a y b i t := by
  obtain ⟨f,hf,he⟩ := ground_uniformize w
    (belongsF 7 0 ⊓ groundOutputDigitF 1 2 3 4 5 6 7) ![w,L,d,a,y,b] (by
      intro i hi
      obtain ⟨j,hj,hs⟩ := H.space.1.1.2 i hi
      obtain ⟨s,hs',hr⟩ := groundFiniteSequence.restrict hb (H.space.1.transitive j hj) hj
      obtain ⟨k,hk,hsk,_⟩ := H.space.index.1.2 s ((H.words s).mpr hs')
      obtain ⟨p,hp,hap,_⟩ := H.parameter.2 i hi
      obtain ⟨q,hq,hyq,_⟩ := H.label.2 k hk
      obtain ⟨u,_,hbu,_⟩ := hb.2 i hi
      obtain ⟨t,ht,he⟩ := ground_emit H.space.1 H.double hp hq u
      refine ⟨t,?_⟩
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundOutputDigit]
      exact ⟨ht,s,k,p,q,u,⟨j,hs,hr⟩,hsk,hap,hyq,hbu,he⟩)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundOutputDigit] at he
  exact ⟨f,hf.bounded_by (fun i t h => (he i t h).1),fun i t h => (he i t h).2⟩

theorem groundLabelCoding.map (H : groundLabelCoding w A B d X L a y) :
    ∃ S F, groundOutputMap w A B d X L a y S F := by
  obtain ⟨S,hS,_⟩ := ground_functions w B
  let φ : Code 7 := functionGraphF 6 0 0 ⊓ allQ (allQ (impQ (graphAtF 6 7 8)
    (groundOutputDigitF 1 2 3 4 5 7 8)))
  obtain ⟨F,hF,hF'⟩ := ground_uniformize S φ ![w,L,d,a,y] (by
    intro b hb
    obtain ⟨f,hf,he⟩ := H.output ((hS b).mp hb)
    refine ⟨f,?_⟩
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_functionGraph,realize_graphAt,realize_groundOutputDigit]
    exact ⟨hf,he⟩)
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_functionGraph,realize_graphAt,realize_groundOutputDigit] at hF'
  change ∀ b f, graphAt F b f → functionGraph f w w ∧
    ∀ i t, graphAt f i t → groundOutputDigit L d a y b i t at hF'
  refine ⟨S,F,H,⟨H.space.1,H.binary,hS,H.space.labels,
    hF.bounded_by (fun b f h => (H.space.labels f).mpr (hF' b f h).1),?_⟩,
    fun b f h => (hF' b f h).2⟩
  intro b c f g m hbf hcg hm hp i hi x
  have hiw := H.space.1.transitive m hm i hi
  obtain ⟨u,_,hu,_⟩ := (hF' _ _ hbf).1.2 i hiw
  obtain ⟨v,_,hv,_⟩ := (hF' _ _ hcg).1.2 i hiw
  have eq : u = v := groundOutputDigit.agree H ((hS b).mp (hF.domain hbf))
    ((hF' _ _ hbf).2 i u hu) ((hF' _ _ hcg).2 i v hv) hm hi hp
  subst v
  exact ⟨fun hx => ((hF' _ _ hbf).1.single hiw hu hx) ▸ hv,
    fun hx => ((hF' _ _ hcg).1.single hiw hv hx) ▸ hu⟩

theorem groundOutputMap.reflect (h : groundOutputMap w A B d X L a y S F)
    (hbf : graphAt F b f) (hcg : graphAt F c g) (hp : samePrefix f g m) :
    samePrefix b c m := by
  intro i hi x
  have same (b' c' f' g' : M) (h1 : graphAt F b' f') (h2 : graphAt F c' g')
      (h3 : samePrefix f' g' m) (hx : graphAt b' i x) : graphAt c' i x := by
    have hf := h.binaryMap
    have hfon : functionOn F S := ⟨_,hf.map⟩
    have hb := (hf.source _).mp (hfon.domain h1)
    have hc := (hf.source _).mp (hfon.domain h2)
    have hiw := (show functionOn b' w from ⟨_,hb⟩).domain hx
    obtain ⟨t,_,ht,_⟩ := (hf.output h1).2 i hiw
    obtain ⟨_,_,_,_,u,_,_,_,_,hu,hu'⟩ := h.digit _ _ h1 _ _ ht
    obtain ⟨_,_,_,_,v,_,_,_,_,hv,hv'⟩ := h.digit _ _ h2 _ _ ((h3 i hi t).mp ht)
    obtain rfl := hb.single hiw hx hu
    have hp' := hu'.parity hv' hf.omega h.coding.double
    obtain ⟨e,o,he,_,hB⟩ := h.coding.binary
    have eq : x = v := by
      rcases (hB x).mp (hb.value hiw hx) with ex | ex
      · exact ((hp'.mp (ex.symm ▸ he)).unique (ex.symm ▸ he)).symm
      rcases (hB v).mp (hc.value hiw hv) with ev | ev
      · exact (hp'.mpr (ev.symm ▸ he)).unique (ev.symm ▸ he)
      · exact ex.trans ev.symm
    exact eq.symm ▸ hv
  exact ⟨same b c f g hbf hcg hp,same c b g f hcg hbf hp.symm⟩

theorem groundOutputMap.lower (h : groundOutputMap w A B d X L a y S F)
    (hbf : graphAt F b f) (hi : belongs i w) : groundLabelBelow a i f i := by
  intro p t hap hft
  obtain ⟨_,_,r,q,_,_,_,har,hyq,_,he⟩ := h.digit _ _ hbf _ _ hft
  obtain rfl := h.coding.parameter.single hi hap har
  have hl : functionOn y w := ⟨_,h.coding.label⟩
  exact (he.lower h.coding.space.1 h.coding.double
    (h.coding.parameter.value hi hap) (h.coding.label.value (hl.domain hyq) hyq)).1

theorem groundOutputMap.inserts (h : groundOutputMap w A B d X L a y S F)
    (hbf : graphAt F b f) (hN : belongs N w) (hfront : groundLabelFront d a z N b y) :
    groundEventuallyLE z f w := by
  refine ⟨N,hN,?_⟩
  intro i hi hni r t hz hft
  obtain ⟨s,k,p,q,u,hword,hsk,hap,hyq,hu,he⟩ := h.digit _ _ hbf _ _ hft
  have hw := h.coding.space.1
  have hni' : isSubset N i := by
    rcases ground_ordinal_compare (hw.member_ordinal hN) (hw.member_ordinal hi) with h | rfl | h
    · exact (hw.member_ordinal hi).1 _ h
    · exact fun _ hx => hx
    · exact (hni h).elim
  have hl : functionOn y w := ⟨_,h.coding.label⟩
  have hpq := he.lower hw h.coding.double
    (h.coding.parameter.value hi hap) (h.coding.label.value (hl.domain hyq) hyq)
  rcases hfront i ⟨u,hu⟩ hni' s hword with ha | ⟨k',hk',hk⟩
  · exact fun x hx => hpq.1 x (ha _ _ hz hap x hx)
  · obtain rfl := h.coding.space.indexDomain.single hsk hk'
    exact fun x hx => hpq.2 x (hk _ _ hz hyq x hx)

end Michael.Internal
