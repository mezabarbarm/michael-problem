module

public import Michael.First.GroundInsertionListsCapture

/-! # Boundedness after a relative Laver extension

The sole additional hypothesis on the label component is the old
list bound: for a suitable width, each slalom in that component admits
a common ground majorant of the old points passing all its tests.
The compact conclusion applies to every branch of the tree in the
larger extension, not only to lifts of the old points.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t D J X w A d a U L : M} {G H : Set M}

def GroundGeneric.oldListBound (hq : GroundGeneric D J H)
    (hs : forcingOrder D J X) (w : M) (K : hq.Extension hs.preorder) : Prop :=
  ∃ g, groundWidth (hq.embed hs w) g ∧
    ∀ Y, groundSlalom (hq.embed hs w) g Y → ∃ h, functionGraph h w w ∧
      ∀ f, belongs f K →
        (∀ i, belongs i (hq.embed hs w) → groundListAdmits (hq.embed hs w) Y f i) →
        ∀ i, belongs i (hq.embed hs w) → groundLabelBelow f i (hq.embed hs h) i

def GroundGeneric.labelListBound (hq : GroundGeneric D J H)
    (hD : groundLabelOrder w A d X D J) (a : M) : Prop :=
  ∀ C y B W S F K, hq.realizesLabel hD y →
    groundOutputMap (hq.embed hD.order w) (hq.embed hD.order A) B (hq.embed hD.order d)
      C W (hq.embed hD.order a) y S F → groundRange F K → hq.oldListBound hD.order w K

namespace GroundProjection

variable [Countable M]
    (π : GroundProjection L P R D J) (ho : forcingOrder P R t)
    (hs : forcingOrder D J X) (hg : GroundGeneric P R G)

theorem bounded_branch (hl : groundRelativeLaver hs R L w) (hw : omegaSet w)
    {C K T : (hg.project ho.preorder π).Extension hs.preorder}
    {B E V x : hg.Extension ho.preorder}
    (hC : baireSpace C ((hg.project ho.preorder π).embed hs w))
    (hB : baireSpace B (hg.embed ho w))
    (hK : groundBranches K C ((hg.project ho.preorder π).embed hs w) T)
    (ht : groundCanonicalTree ((hg.project ho.preorder π).embed hs U) K T)
    (htrace : GroundSetTrace (hg.project ho.preorder π) hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hfin : groundFiniteLevels T ((hg.project ho.preorder π).embed hs w))
    (hold : (hg.project ho.preorder π).oldListBound hs w K) (hx : belongs x E) :
    ∃ h, functionGraph h w w ∧ ∀ i, belongs i (hg.embed ho w) →
      groundLabelBelow x i (hg.embed ho h) i := by
  obtain ⟨g,hg',hlist⟩ := hold
  obtain ⟨Y,hY,hcap⟩ := π.capture_branch ho hs hg hl htrace hE hfin hx hg'
  obtain ⟨h,hh,hbound⟩ := hlist Y hY
  exact ⟨h,hh,hcap.bound hw hC hB hK ht htrace hE hfin hx hh hbound⟩


theorem insertion_compact_bounded (H : groundLabelOrder w A d X D J)
    (hl : groundRelativeLaver H.order R L w)
    (hold : (hg.project ho.preorder π).labelListBound H a)
    (ha : functionGraph a w w) {B : hg.Extension ho.preorder}
    (hB : baireSpace B (hg.embed ho w)) :
    ∃ E, isSubset E B ∧ baireCompact E B (hg.embed ho w) ∧ (∃ f, belongs f E) ∧
      (∀ f, belongs f E → ∀ m, belongs m (hg.embed ho w) →
        ∃ g, belongs g E ∧ samePrefix f g m ∧ g ≠ f) ∧
      (∀ f, belongs f E → ∀ i, belongs i (hg.embed ho w) →
        groundLabelBelow (hg.embed ho a) i f i) ∧
      (∀ Z, groundInsertionFamily w a Z → ∃ z, belongs z Z ∧ functionGraph z w w ∧
        groundUltraMono z ∧ ∃ f, belongs f E ∧ groundEventuallyLE (hg.embed ho z) f (hg.embed ho w)) ∧
      (∀ x, belongs x E → ∃ h, functionGraph h w w ∧
        ∀ i, belongs i (hg.embed ho w) → groundLabelBelow x i (hg.embed ho h) i) := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc H.order
  let _ := hg.zfc ho
  obtain ⟨C,hC,_⟩ := ground_functions (hq.embed H.order w) (hq.embed H.order w)
  obtain ⟨K,hsub,_,⟨f,hf⟩,hperf,hlow,hins,y,B',W,S,F,hy,hmap,hrange⟩ :=
    hq.insertion_compact H ha (C := C) hC
  obtain ⟨U,hU,_⟩ := ground_sequences w H.1.1
  obtain ⟨T,hT,hTU,hK,hfin⟩ :=
    hmap.binaryMap.tree hrange (hq.embed_sequences H.order H.1.1 hU)
  obtain ⟨V,E,htr,hE,hc,hmem⟩ :=
    π.lift_compact_tree ho H.order hg H.1.1 hC hTU hK hfin hB
  obtain ⟨g,hfg,_⟩ := π.lift_real ho H.order hg ((hC f).mp (hsub f hf))
  refine ⟨E,fun _ hx => ((hE _).mp hx).1,hc,⟨g,(hmem f g hfg).mp hf⟩,?_,?_,?_,
    fun _ hx => π.bounded_branch ho H.order hg hl H.1.1 hC hB hK hT htr hE hfin
      (hold C y B' W S F K hy hmap hrange) hx⟩
  · intro x hx m hm
    obtain ⟨f',g',r,s,hf',hg',hr,hs,hxr,hxs,hne⟩ :=
      π.two_approximants ho H.order hg H.1.1 hC hB hK hT htr hE hperf hx hm
    by_cases h : r = x
    · exact ⟨s,(hmem _ _ hs).mp hg',hxs,fun he => hne (h.trans he.symm)⟩
    · exact ⟨r,(hmem _ _ hr).mp hf',hxr,h⟩
  · intro x hx i hi u v hu hv
    obtain ⟨m,hm,hstep⟩ := (hg.embed_omega ho H.1.1).1.2 i hi
    obtain ⟨f',_,r,_,hf',_,hr,_,hxr,_,_⟩ :=
      π.two_approximants ho H.order hg H.1.1 hC hB hK hT htr hE hperf hx hm
    obtain ⟨e,_,he⟩ := H.1.1.1.1
    have h : groundLeFrom (hq.embed H.order a) f' (hq.embed H.order e) (hq.embed H.order w) :=
      fun j hj _ => hlow f' hf' j hj
    have h' := (π.trace_checked ho H.order hg ha).leFrom hr h
    exact h' i hi (hg.embed_empty ho he i) u v hu ((hxr i ((hstep i).mpr (.inr rfl)) v).mp hv)
  · intro Z hZ
    obtain ⟨z,hz,hzf,hmono,f',hf',hle⟩ := hins Z hZ
    obtain ⟨g',hr,_⟩ := π.lift_real ho H.order hg ((hC f').mp (hsub f' hf'))
    exact ⟨z,hz,hzf,hmono,g',(hmem f' g' hr).mp hf',
      ((π.trace_checked ho H.order hg hzf).eventually_iff hr).mp hle⟩

end GroundProjection
end Michael.Internal

