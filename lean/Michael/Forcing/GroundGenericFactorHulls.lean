module

public import Michael.Forcing.GroundGenericMatchedHulls
public import Michael.Forcing.GroundRelativeLaverProjection
public import Michael.Forcing.GroundRelativeLaverPredensityHulls

/-!
# Simultaneous matching for all quotients of a fixed carrier

No parameter recording all the new dense sets is needed downstairs.
For an old carrier V the relation in V × P with entry (x,d) if d
forces check x to be in a name suffices. Upstairs we close under
choosing one such relation and taking the traces of old dense sets.
-/


@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {A V : M} {p : M → Prop}

theorem GroundGeneric.member_relation (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (V : M) (D : hg.Extension ho.preorder) :
    ∃ J, (∀ z, belongs z J → ∃ x, belongs x V ∧ ∃ d, belongs d P ∧ pairCode z x d) ∧
      ∀ x, belongs x V → (belongs (hg.embed ho x) D ↔ ∃ d ∈ G, graphAt J x d) := by
  obtain ⟨N,rfl⟩ := hg.interpret_surjective ho.preorder D
  obtain ⟨J,hJ⟩ := ground_graph V P
    (exQ (checkedNameF 0 2 4 6 ⊓ groundForceMemF 0 1 5 6 3)) ![P,R,t,N.val]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_checkedName,
    realize_groundForceMem] at hJ
  change ∀ z, belongs z J ↔ ∃ x, belongs x V ∧ ∃ d, belongs d P ∧
    (∃ c, checkedName P t x c ∧ groundForceMem P R d c N.val) ∧ pairCode z x d at hJ
  refine ⟨J,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,d,hd,_,hp⟩ := (hJ z).mp hz
    exact ⟨x,hx,d,hd,hp⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨d,hd,hm⟩ := (hg.interpret_mem ho.preorder (ho.check x) N).mp h
    obtain ⟨z,hz⟩ := pairCode_exists x d
    exact ⟨d,hd,z,(hJ z).mpr ⟨x,hx,d,hg.domain hd,⟨_,ho.checked x,hm⟩,hz⟩,hz⟩
  · rintro ⟨d,hd,z,hz,hp⟩
    obtain ⟨u,_,q,_,⟨c,hc,hm⟩,hp'⟩ := (hJ z).mp hz
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    obtain rfl := hc.unique (ho.checked x)
    exact (hg.interpret_mem ho.preorder (ho.check x) N).mpr ⟨d,hd,hm⟩

theorem GroundGeneric.match_factor_hulls [Countable M] (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hproper : groundProper P R w)
    (ha : groundParameters P R A) {B : hg.Extension ho.preorder}
    (hsub : isSubset (hg.embed ho A) B) (hvA : isSubset V A) (hpv : isSubset P V)
    (hsets : ∀ D, isSubset D V → belongs D A)
    (hrels : ∀ J, (∀ z, belongs z J → ∃ x, belongs x V ∧ ∃ d, belongs d V ∧ pairCode z x d) →
      belongs J A)
    (hpow : ∀ D', isSubset D' (hg.embed ho V) → belongs D' B)
    {q : hg.Extension ho.preorder → Prop}
    (hp : groundClosedSets w A p) (hq : groundClosedSets (hg.embed ho w) B q) :
    ∃ E U, isSubset E A ∧ embeds E w ∧ p E ∧ isSubset U B ∧ embeds U (hg.embed ho w) ∧
      q U ∧ (∀ S Q Z, isSubset S V → isSubset Q (hg.embed ho V) → belongs Q U →
        groundFactorHull hg ho S E Q Z U) ∧ intersectionSet (hg.embed ho E) U (hg.embed ho A) ∧
      ∃ r ∈ G, groundMasterOn P R E r := by
  let _ := hg.zfc ho
  have hω := hg.embed_omega ho hw
  obtain ⟨H,hH⟩ := ho.filter_name
  let Γ := hg.interpret ho.preorder H
  have hf : ∀ d, belongs (hg.embed ho d) Γ ↔ d ∈ G := hH G hg
  have h₁ := groundClosedSets.binary hω B (intersectionSetF 2 0 1)
    (default : Fin 0 → hg.Extension ho.preorder)
    (fun D E F => intersectionSet F D E) (fun _ _ _ => realize_intersectionSet _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun x => (e x).trans (e' x).symm)
  have h₂ := groundClosedSets.choose hω B
    (belongsF 5 0 ⊓ allQ (impQ (belongsF 6 1) (iffQ (belongsF 6 3)
      (exQ (belongsF 7 2 ⊓ graphAtF 5 6 7))))) ![hg.embed ho A,hg.embed ho V,Γ]
    (fun D _ J => belongs J (hg.embed ho A) ∧ ∀ x, belongs x (hg.embed ho V) →
      (belongs x D ↔ ∃ d, belongs d Γ ∧ graphAt J x d))
    (by
      intro _ _ _
      simp only [groundStep,allQ,impQ,iffQ,exQ,BoundedFormula.realize_all,
        BoundedFormula.realize_imp,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
        BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
      rfl)
  obtain ⟨E,U,hEA,hEw,he,hUB,hUw,⟨hu,hint,hsel⟩,hi,hm⟩ :=
    hg.match_closed_sets ho hw hproper ha hsub hp (hq.and hω (h₁.and hω h₂))
  refine ⟨E,U,hEA,hEw,he,hUB,hUw,hu,?_,hi,hm⟩
  have equiv (x : M) (hx : belongs x A) : belongs x E ↔ belongs (hg.embed ho x) U := by
    rw [← hg.embed_mem ho x E,hi]
    exact ⟨And.left,fun h => ⟨h,(hg.embed_mem ho x A).mpr hx⟩⟩
  intro S Q Z hsv hqv hqu
  refine ⟨fun x hx => equiv _ (hvA _ (hsv _ hx)),?_,?_⟩
  · intro D hd hds D' ht
    have hda := hsets D (fun _ h => hsv _ (hds _ h))
    exact hint Q hqu _ ((equiv D hda).mp hd) D'
      (hpow D' (fun x h => hqv _ ((ht x).mp h).1)) ht
  intro D hd _
  obtain ⟨J,hJ,hr⟩ := hg.member_relation ho V D
  have hja := hrels J (by
    intro z hz
    obtain ⟨x,hx,d,hpd,hz'⟩ := hJ z hz
    exact ⟨x,hx,d,hpv _ hpd,hz'⟩)
  have hja' := (hg.embed_mem ho J A).mpr hja
  obtain ⟨J',hju,hja'',hread⟩ := hsel D hd D hd (by
    refine ⟨_,hsub _ hja',hja',?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho x V).mp hx
    rw [hr y hy]
    constructor
    · rintro ⟨d,hd,hg'⟩
      exact ⟨_,(hf d).mpr hd,(hg.embed_graph ho J y d).mpr hg'⟩
    · rintro ⟨d,hd,he⟩
      obtain ⟨z,a,hza,hyz,rfl⟩ := (hg.graph_embed_iff ho J _ d).mp he
      obtain rfl := hg.embed_injective ho hyz
      exact ⟨a,(hf a).mp hd,hza⟩)
  obtain ⟨K,hk,rfl⟩ := (hg.belongs_embed_iff ho J' A).mp hja''
  refine ⟨K,(equiv K hk).mpr hju,?_⟩
  intro x hx
  rw [hread _ ((hg.embed_mem ho x V).mpr (hsv _ hx))]
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨z,a,hza,hxz,rfl⟩ := (hg.graph_embed_iff ho K _ d).mp he
    obtain rfl := hg.embed_injective ho hxz
    exact ⟨a,(hf a).mp hd,hza⟩
  · rintro ⟨d,hd,he⟩
    exact ⟨_,(hf d).mpr hd,(hg.embed_graph ho K x d).mpr he⟩

end Michael.Internal
