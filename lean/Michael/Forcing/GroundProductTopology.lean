module

public import Michael.Forcing.GroundSmallCodes

/-!
# The product topology in an arbitrary model of ZFC

The product and its topology are sets of the prescribed structure. The
neighborhoods are exactly the rectangles in the Michael sentence.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {X T B w P U V W A f g m k : M}

theorem cartesian.graphAt_iff (h : cartesian P X B) (x f : M) :
    graphAt P x f ↔ belongs x X ∧ belongs f B := by
  obtain ⟨p,hp⟩ := pairCode_exists x f
  rw [Michael.Internal.graphAt_iff hp P,h p]
  constructor
  · rintro ⟨x',hx,f',hf,hp'⟩
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact ⟨hx,hf⟩
  · exact fun ⟨hx,hf⟩ => ⟨x,hx,f,hf,hp⟩

theorem ground_intersection_set (U V : M) : ∃! W, intersectionSet W U V := by
  obtain ⟨W,hW⟩ := ground_separate U (belongsF 1 0) ![V]
  have hw : intersectionSet W U V := by
    intro x
    simp only [hW,realize_belongs]
    rfl
  exact ⟨W,hw,fun Z hz => extensionality fun x => (hz x).trans (hw x).symm⟩

theorem intersectionSet.graphAt_iff (h : intersectionSet W U V) (x f : M) :
    graphAt W x f ↔ graphAt U x f ∧ graphAt V x f := by
  obtain ⟨p,hp⟩ := pairCode_exists x f
  exact (Michael.Internal.graphAt_iff hp W).trans ((h p).trans
    ((Michael.Internal.graphAt_iff hp U).symm.and (Michael.Internal.graphAt_iff hp V).symm))

theorem unionSet.graphAt_iff (h : unionSet W A) (x f : M) :
    graphAt W x f ↔ ∃ U, belongs U A ∧ graphAt U x f := by
  obtain ⟨p,hp⟩ := pairCode_exists x f
  rw [Michael.Internal.graphAt_iff hp W,h p]
  exact exists_congr fun U => and_congr_right fun _ => (Michael.Internal.graphAt_iff hp U).symm

omit [M ⊨ ZFC.theory] in
theorem samePrefix.restrict (h : samePrefix f g k) (hm : isSubset m k) : samePrefix f g m :=
  fun x hx z => h x (hm x hx) z

theorem productOpen.full (hw : omegaSet w) (hP : cartesian P X B) (hT : topology X T) :
    productOpen P P X T B w := by
  refine ⟨fun _ h => h,fun x hx f hf _ => ?_⟩
  obtain ⟨m,hm,_⟩ := hw.1.1
  exact ⟨X,hT.1,hx,m,hm,fun y hy g hg _ => (hP.graphAt_iff y g).mpr ⟨hy,hg⟩⟩

theorem productOpen.empty (he : isEmptySet U) : productOpen U P X T B w := by
  refine ⟨fun x hx => (he x hx).elim,fun x _ f _ hf => ?_⟩
  obtain ⟨p,hp,_⟩ := hf
  exact (he p hp).elim

theorem productOpen.inter (hw : omegaSet w) (hT : topology X T)
    (hU : productOpen U P X T B w) (hV : productOpen V P X T B w)
    (hW : intersectionSet W U V) : productOpen W P X T B w := by
  refine ⟨fun p hp => hU.1 p ((hW p).mp hp).1,?_⟩
  intro x hx f hf hxf
  obtain ⟨hxu,hxv⟩ := (hW.graphAt_iff x f).mp hxf
  obtain ⟨U',hu,hxu,m,hm,hrectu⟩ := hU.2 x hx f hf hxu
  obtain ⟨V',hv,hxv,n,hn,hrectv⟩ := hV.2 x hx f hf hxv
  obtain ⟨Z,hz,hZ⟩ := hT.2.2.2.1 U' hu V' hv
  obtain ⟨k,hk,hmk,hnk⟩ := hw.bound_step hm hn
  have hnsub : isSubset n k := (hw.member_ordinal hk).1 n hnk
  refine ⟨Z,hz,(hZ x).mpr ⟨hxu,hxv⟩,k,hk,?_⟩
  intro y hy g hg hfg
  obtain ⟨hyu,hyv⟩ := (hZ y).mp hy
  exact (hW.graphAt_iff y g).mpr
    ⟨hrectu y hyu g hg (hfg.restrict hmk),hrectv y hyv g hg (hfg.restrict hnsub)⟩

theorem productOpen.union (hA : ∀ U, belongs U A → productOpen U P X T B w)
    (hW : unionSet W A) : productOpen W P X T B w := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨U,hu,hp⟩ := (hW p).mp hp
    exact (hA U hu).1 p hp
  · intro x hx f hf hxf
    obtain ⟨U,hu,hxu⟩ := (hW.graphAt_iff x f).mp hxf
    obtain ⟨V,hv,hxv,m,hm,hrect⟩ := (hA U hu).2 x hx f hf hxu
    exact ⟨V,hv,hxv,m,hm,fun y hy g hg hfg =>
      (hW.graphAt_iff y g).mpr ⟨U,hu,hrect y hy g hg hfg⟩⟩

theorem ground_product_topology (hw : omegaSet w) (hP : cartesian P X B)
    (hT : topology X T) :
    ∃ S, productTopology S P X T B w ∧ topology P S := by
  obtain ⟨Q,hQ⟩ := ground_powerset P
  obtain ⟨S,hS⟩ := ground_separate Q (productOpenF 5 0 1 2 3 4) ![P,X,T,B,w]
  have hs : productTopology S P X T B w := by
    intro U
    simp only [hS,realize_productOpen]
    exact ⟨And.right,fun hu => ⟨(hQ U).mpr hu.1,hu⟩⟩
  refine ⟨S,hs,(hs P).mpr (productOpen.full hw hP hT),?_,
    (fun U hu => ((hs U).mp hu).1),?_,?_⟩
  · obtain ⟨E,hE⟩ := ground_separate P (.falsum : Code 1) (default : Fin 0 → M)
    have he : isEmptySet E := fun x hx => ((hE x).mp hx).2
    exact ⟨E,(hs E).mpr (productOpen.empty he),he⟩
  · intro U hu V hv
    obtain ⟨W,hW,_⟩ := ground_intersection_set U V
    exact ⟨W,(hs W).mpr (productOpen.inter hw hT ((hs U).mp hu) ((hs V).mp hv) hW),hW⟩
  · intro A hA
    obtain ⟨W,hW⟩ := ground_union A
    exact ⟨W,(hs W).mpr (productOpen.union (fun U hu => (hs U).mp (hA U hu)) hW),hW⟩

end Michael.Internal
