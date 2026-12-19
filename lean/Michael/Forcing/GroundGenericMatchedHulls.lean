module

public import Michael.Forcing.GroundClosedDecisions

/-!
# Matching ground and extension hulls at a prescribed generic

The ground and extension closure requirements may be given independently.
The extension operation is normalized outside the generic in question; thus
its smallness is forced everywhere, while its intended interpretation is
required only in the fixed extension.
-/


@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {A : M} {p : M → Prop}

theorem GroundGeneric.master_in_hull (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hproper : groundProper P R w)
    (ha : groundParameters P R A) (hp : groundClosedSets w A p) :
    ∃ E, isSubset E A ∧ embeds E w ∧ p E ∧ ∃ r ∈ G, groundMasterOn P R E r := by
  obtain ⟨Y,F,hY,hF,hpY⟩ := hproper
  obtain ⟨B,hB⟩ := ground_union₂ Y A
  have hyB : isSubset Y B := fun x h => (hB x).mpr (.inl h)
  have haB : isSubset A B := fun x h => (hB x).mpr (.inr h)
  have hproper' := (hpY.enlarge hw hY hF hyB).project hw haB
  obtain ⟨K,hK,hh⟩ := hp.and hw hproper'
  obtain ⟨D,hD⟩ := ground_separate P
    (exQ (isSubsetF 6 0 ⊓ (embedsF 6 1 ⊓ (groundOpClosedF 1 2 6 ⊓ groundMasterOnF 3 4 6 5))))
    ![A,w,K,P,R]
  have hd (r : M) : belongs r D ↔ belongs r P ∧
      ∃ E, isSubset E A ∧ embeds E w ∧ groundOpClosed w K E ∧ groundMasterOn P R E r := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_isSubset,
      realize_embeds,realize_groundOpClosed,realize_groundMasterOn]
    rfl
  obtain ⟨s,hsg,hs⟩ := hg.local_meet ho.preorder (hg.top_mem ho) D (by
    intro r hr _
    obtain ⟨S,hS⟩ := doubleton_exists r r
    have hs := singleton_iff.mpr hS
    obtain ⟨z,hz,_⟩ := hw.1.1
    have hsw : embeds S w := hw.indexSize.adjoin (x := r) (embeds.subset (hw.transitive _ hz))
      (fun _ h => .inr ((hs _).mp h))
    have hsa : isSubset S A := fun _ h => ((hs _).mp h).symm ▸ ha.1 _ hr
    obtain ⟨E,hsE,hEA,hEw,hcl⟩ := hK.close hw hsa hsw
    obtain ⟨_,U,_,_,hpu,hi⟩ := hh E hEA hEw hcl
    obtain ⟨s,hsr,hm⟩ := hpu r hr ((hi r).mp (hsE r ((hs r).mpr rfl))).1
    refine ⟨s,hsr,(hd s).mpr ⟨(ho.2.1 _ _ hsr).1,E,hEA,hEw,hcl,?_⟩⟩
    intro D hd hD a ha'
    obtain ⟨d,hdu,hdd,hc⟩ := hm D ((hi D).mp hd).1 hD a ha'
    exact ⟨d,(hi d).mpr ⟨hdu,ha.1 _ (hD.1 _ hdd)⟩,hdd,hc⟩)
  obtain ⟨_,E,hEA,hEw,hcl,hm⟩ := (hd s).mp hs
  exact ⟨E,hEA,hEw,(hh E hEA hEw hcl).1,s,hsg,hm⟩

theorem GroundGeneric.match_closed_sets [Countable M] (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hproper : groundProper P R w)
    (ha : groundParameters P R A) {B : hg.Extension ho.preorder}
    (hsub : isSubset (hg.embed ho A) B) {q : hg.Extension ho.preorder → Prop}
    (hp : groundClosedSets w A p) (hq : groundClosedSets (hg.embed ho w) B q) :
    ∃ E U, isSubset E A ∧ embeds E w ∧ p E ∧ isSubset U B ∧ embeds U (hg.embed ho w) ∧
      q U ∧ intersectionSet (hg.embed ho E) U (hg.embed ho A) ∧
      ∃ r ∈ G, groundMasterOn P R E r := by
  let _ := hg.zfc ho
  obtain ⟨F',hF',he⟩ := hq.project (hg.embed_omega ho hw) hsub
  obtain ⟨N,hN⟩ := hg.interpret_surjective ho.preorder F'
  let φ : Code 4 := groundOpSmallF 0 1 3 ⊓ impQ (groundOpSmallF 0 1 2) (sameF 3 2)
  let v : Fin 3 → GroundName P := ![ho.check w,ho.check A,N]
  obtain ⟨F,hf⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 φ v (by
    intro H hh _
    let _ := hh.zfc ho
    simp only [φ,impQ,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
      realize_groundOpSmall,realize_same]
    change ∃ f, groundOpSmall (hh.embed ho w) (hh.embed ho A) f ∧
      (groundOpSmall (hh.embed ho w) (hh.embed ho A) (hh.interpret ho.preorder N) →
        f = hh.interpret ho.preorder N)
    by_cases h : groundOpSmall (hh.embed ho w) (hh.embed ho A) (hh.interpret ho.preorder N)
    · exact ⟨_,h,fun _ => rfl⟩
    · have hω := hh.embed_omega ho hw
      obtain ⟨e,hwe,hem⟩ := hω.1.1
      refine ⟨e,?_,fun h' => (h h').elim⟩
      intro u _
      refine ⟨e,embeds.subset (hω.transitive _ hwe),?_⟩
      rintro y ⟨a,ha,_⟩
      exact (hem a ha).elim)
  have valid (H : Set M) (hh : GroundGeneric P R H) :
      groundOpSmall (hh.embed ho w) (hh.embed ho A) (hh.interpret ho.preorder F) ∧
      (groundOpSmall (hh.embed ho w) (hh.embed ho A) (hh.interpret ho.preorder N) →
        hh.interpret ho.preorder F = hh.interpret ho.preorder N) := by
    have h := hf H hh (hh.top_mem ho)
    simp only [φ,impQ,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
      realize_groundOpSmall,realize_same] at h
    exact h
  have hF : hg.interpret ho.preorder F = F' :=
    ((valid G hg).2 (hN.symm ▸ hF')).trans hN
  have hop := groundClosedSets.op_lift hw ha ho (X := A) (fun _ => id)
    ⟨t,ha.1 _ ho.2.2.2.1⟩ F (fun H hh => (valid H hh).1)
  obtain ⟨E,hEA,hEw,⟨he',hcl⟩,r,hr,hm⟩ :=
    hg.master_in_hull ho hw hproper ha (hp.and hw hop)
  have hcl' := hcl r hm G hg hr E (fun x => ⟨fun hx => ⟨hx,hEA x hx⟩,And.left⟩)
  rw [hF] at hcl'
  obtain ⟨U,hUB,hUw,hu,hi⟩ := he (hg.embed ho E) ((hg.embed_subset ho E A).mpr hEA)
    (hg.embed_embeds ho hEw) hcl'
  exact ⟨E,U,hEA,hEw,he',hUB,hUw,hu,hi,r,hr,hm⟩

end Michael.Internal
