module

public import Michael.Forcing.GroundProperOps

/-!
# Closure requirements for countable sets of parameters

This notation packages a construction of an internal relation with
countable rows. The predicate on closed sets need not itself be
definable. The operation used to witness it is always internal.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R w U A B F : M} {p q : M → Prop}

def groundClosedSets (w A : M) (p : M → Prop) : Prop :=
  ∃ F, groundOpSmall w A F ∧
    ∀ U, isSubset U A → embeds U w → groundOpClosed w F U → p U

theorem groundClosedSets.imp (h : groundClosedSets w A p)
    (e : ∀ U, isSubset U A → embeds U w → p U → q U) : groundClosedSets w A q := by
  obtain ⟨F,hf,h⟩ := h
  exact ⟨F,hf,fun U hs hc ho => e U hs hc (h U hs hc ho)⟩

variable [M ⊨ ZFC.theory]

theorem groundClosedSets.and (h : groundClosedSets w A p) (hw : omegaSet w)
    (h' : groundClosedSets w A q) : groundClosedSets w A (fun U => p U ∧ q U) := by
  obtain ⟨F,hf,h⟩ := h
  obtain ⟨G,hg,h'⟩ := h'
  obtain ⟨H,hh,he⟩ := groundOpSmall.combine hw hf hg
  exact ⟨H,hh,fun U hs hc ho => ⟨h U hs hc (he U ho).1,h' U hs hc (he U ho).2⟩⟩

theorem groundClosedSets.of_subsets (h : groundClosedSets w A p) (hw : omegaSet w)
    (hs : isSubset A B) :
    groundClosedSets w B (fun U => ∃ V, intersectionSet V U A ∧ p V) := by
  obtain ⟨F,hf,h⟩ := h
  let r := fun t y => groundFiniteSequence t A w ∧ graphAt F t y
  obtain ⟨G,hg,he⟩ := groundOpSmall.of_formula hw B
    (groundFiniteSequenceF 3 0 1 ⊓ graphAtF 2 3 4) ![A,w,F] r (by
      intro t y
      simp only [BoundedFormula.realize_inf,realize_groundFiniteSequence,realize_graphAt]
      rfl) (by
      intro t _
      by_cases ht : groundFiniteSequence t A w
      · obtain ⟨X,hx,hx'⟩ := hf t ht
        exact ⟨X,hx,fun y hy => ⟨hs _ (hx' y hy.2).1,(hx' y hy.2).2⟩⟩
      · obtain ⟨z,hz,_⟩ := hw.1.1
        exact ⟨z,embeds.subset (hw.transitive _ hz),fun _ hy => (ht hy.1).elim⟩)
  refine ⟨G,hg,fun U hu hc ho => ?_⟩
  obtain ⟨V,hv⟩ := ground_separate U (belongsF 1 0) ![A]
  simp only [realize_belongs] at hv
  have hv' : intersectionSet V U A := hv
  have hvU : isSubset V U := fun x hx => ((hv' x).mp hx).1
  have hvA : isSubset V A := fun x hx => ((hv' x).mp hx).2
  refine ⟨V,hv',h V hvA (hc.of_subset hvU) ?_⟩
  intro t ht y hy
  obtain ⟨_,_,ht'⟩ := hf t (ht.widen hvA)
  exact (hv' y).mpr ⟨ho t (ht.widen hvU) y
    ((he t ((ht.widen hvU).widen hu) y).mpr ⟨ht.widen hvA,hy⟩),(ht' y hy).1⟩

theorem groundProperOn.enlarge (hp : groundProperOn P R w A F)
    (hw : omegaSet w) (ha : groundParameters P R A)
    (hf : groundOpSmall w A F) (hs : isSubset A B) :
    groundClosedSets w B (fun U => ∀ p, belongs p P → belongs p U →
      ∃ q, graphAt R q p ∧ groundMasterOn P R U q) := by
  let p := fun U => ∀ p, belongs p P → belongs p U →
    ∃ q, graphAt R q p ∧ groundMasterOn P R U q
  have h : groundClosedSets w A p := ⟨F,hf,hp⟩
  apply (h.of_subsets hw hs).imp
  rintro U _ _ ⟨V,hv,h⟩ p hp hu
  obtain ⟨q,hq,hm⟩ := h p hp ((hv p).mpr ⟨hu,ha.1 _ hp⟩)
  refine ⟨q,hq,fun D hd hd' r hr => ?_⟩
  obtain ⟨d,hdv,hdD,hc⟩ := hm D ((hv D).mpr ⟨hd,ha.2 D hd'⟩) hd' r hr
  exact ⟨d,((hv d).mp hdv).1,hdD,hc⟩

theorem ground_pair_sequence {z s x y : M} (hw : omegaSet w) (hz : belongs z w)
    (hs : isSuccessor z s) (hx : belongs x U) (hy : belongs y U) :
    ∃ t, groundFiniteSequence t U w ∧ graphAt t z x ∧ graphAt t s y := by
  obtain ⟨s',hs',h⟩ := hw.1.2 z hz
  obtain rfl : s' = s := extensionality fun a => (h a).trans (hs a).symm
  obtain ⟨u,hu,hsu⟩ := hw.1.2 _ hs'
  have hzs := (hs z).mpr (.inr rfl)
  have hsu' := (hsu _).mpr (.inr rfl)
  have hzu := (hsu z).mpr (.inl hzs)
  have hne : s' ≠ z := by
    intro e
    exact ground_not_self z (e ▸ hzs)
  let r := fun i v => (i = z ∧ v = x) ∨ (i ≠ z ∧ v = y)
  obtain ⟨t,ht,he⟩ := ground_definable_function u U
    ((sameF 3 0 ⊓ sameF 4 1) ⊔ (notQ (sameF 3 0) ⊓ sameF 4 2)) ![z,x,y] r (by
      intro i v
      simp only [BoundedFormula.realize_sup,BoundedFormula.realize_inf,notQ,
        BoundedFormula.realize_not,realize_same]
      rfl) (by
      intro i _
      by_cases hi : i = z <;> simp [r,hi]) (by
      rintro i _ v (⟨_,rfl⟩|⟨_,rfl⟩)
      · exact hx
      · exact hy)
  exact ⟨t,⟨u,hu,ht⟩,(he z hzu x).mpr (.inl ⟨rfl,rfl⟩),
    (he s' hsu' y).mpr (.inr ⟨hne,rfl⟩)⟩

/-- Close under a partial binary operation whenever the output is also
a parameter. The relation can be any fixed formula with parameters. -/
theorem groundClosedSets.binary (hw : omegaSet w) (A : M)
    (φ : Code (n+3)) (v : Fin n → M) (r : M → M → M → Prop)
    (hr : ∀ x y z, groundStep φ v x y z ↔ r x y z)
    (hu : ∀ x y z z', r x y z → r x y z' → z = z') :
    groundClosedSets w A (fun U => ∀ x, belongs x U → ∀ y, belongs y U →
      ∀ z, belongs z A → r x y z → belongs z U) := by
  obtain ⟨a,ha,_⟩ := hw.1.1
  obtain ⟨d,hd,had⟩ := hw.1.2 a ha
  let b := fun k : Fin n =>
    k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let a' := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let d' := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc
  let A' := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc
  let t' := (Fin.last (n+3)).castSucc.castSucc.castSucc
  let z' := (Fin.last (n+4)).castSucc.castSucc
  let x' := (Fin.last (n+5)).castSucc
  let y' := Fin.last (n+6)
  let ψ := exQ (exQ (belongsF z' A' ⊓ (graphAtF t' a' x' ⊓ (graphAtF t' d' y' ⊓
    groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b x') y') z')))))
  let e : Fin (n+3) → M := Fin.snoc (Fin.snoc (Fin.snoc v a) d) A
  let s := fun t z => ∃ x y, belongs z A ∧ graphAt t a x ∧ graphAt t d y ∧ r x y z
  have eq (t z : M) : ψ.Realize default (Fin.snoc (Fin.snoc e t) z) ↔ s t z := by
    have hb (j k : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc e t) z) j) k ∘ b = v := by
      funext u
      simp only [b,e,Function.comp_apply,Fin.snoc_castSucc]
    simp only [ψ,a',d',A',t',z',x',y',exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt,realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,
      Fin.snoc_castSucc,hb]
    simp only [e,Fin.snoc_last,Fin.snoc_castSucc,s]
    exact exists_congr fun j => exists_congr fun k => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => hr j k z
  obtain ⟨G,hg,he⟩ := groundOpSmall.of_formula hw A ψ e s eq (by
    rintro t ⟨i,_,ht⟩
    have ht' : functionOn t i := ⟨A,ht⟩
    have h0 := embeds.subset (hw.transitive _ ha)
    by_cases h : ∃ z, s t z
    · obtain ⟨z,x,y,_,hx,hy,hz⟩ := h
      obtain ⟨V,hv⟩ := doubleton_exists z z
      have hs := singleton_iff.mpr hv
      refine ⟨V,hw.indexSize.adjoin (x := z) h0 (fun _ h => .inr ((hs _).mp h)),?_⟩
      rintro z' ⟨x',y',hz',hx',hy',h⟩
      obtain rfl := ht'.single hx hx'
      obtain rfl := ht'.single hy hy'
      exact ⟨hz',(hs z').mpr (hu _ _ _ _ h hz)⟩
    · exact ⟨a,h0,fun z hz => (h ⟨z,hz⟩).elim⟩)
  refine ⟨G,hg,fun U hU _ ho x hx y hy z hz h => ?_⟩
  obtain ⟨t,ht,hx',hy'⟩ := ground_pair_sequence hw ha had hx hy
  exact ho t ht z ((he t (ht.widen hU) z).mpr ⟨x,y,hz,hx',hy',h⟩)

theorem groundClosedSets.constant (hw : omegaSet w) {d : M} (hd : belongs d A) :
    groundClosedSets w A (fun U => ∀ x, belongs x U → belongs d U) := by
  have h := groundClosedSets.binary hw A (sameF 3 0) ![d] (fun _ _ z => z = d)
    (fun _ _ _ => realize_same _ _ _ _) (fun _ _ _ _ e f => e.trans f.symm)
  exact h.imp (fun _ _ _ g x hx => g x hx x hx d hd rfl)

theorem groundClosedSets.pair (hw : omegaSet w) (A : M) :
    groundClosedSets w A (fun U => ∀ x, belongs x U → ∀ y, belongs y U →
      ∀ z, belongs z A → pairCode z x y → belongs z U) :=
  groundClosedSets.binary hw A (pairCodeF 2 0 1) (default : Fin 0 → M)
    (fun x y z => pairCode z x y) (fun _ _ _ => realize_pairCode _ _ _ _ _)
    (fun _ _ _ _ e f => e.unique f)

theorem groundClosedSets.unpair (hw : omegaSet w) (A : M) :
    groundClosedSets w A (fun U => ∀ z, belongs z U → ∀ x y, belongs x A → belongs y A →
      pairCode z x y → belongs x U ∧ belongs y U) := by
  have h := groundClosedSets.binary hw A (exQ (pairCodeF 0 2 3)) (default : Fin 0 → M)
    (fun z _ x => ∃ y, pairCode z x y) (by
      intro z _ x
      simp only [groundStep,exQ,BoundedFormula.realize_ex,realize_pairCode]
      rfl) (by
      rintro _ _ _ _ ⟨_,e⟩ ⟨_,f⟩
      exact (e.inj f).1)
  have h' := groundClosedSets.binary hw A (exQ (pairCodeF 0 3 2)) (default : Fin 0 → M)
    (fun z _ y => ∃ x, pairCode z x y) (by
      intro z _ y
      simp only [groundStep,exQ,BoundedFormula.realize_ex,realize_pairCode]
      rfl) (by
      rintro _ _ _ _ ⟨_,e⟩ ⟨_,f⟩
      exact (e.inj f).2)
  exact (h.and hw h').imp fun _ _ _ g z hz x y hx hy e =>
    ⟨g.1 z hz z hz x hx ⟨y,e⟩,g.2 z hz z hz y hy ⟨x,e⟩⟩

end Michael.Internal
