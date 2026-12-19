module

public import Michael.Forcing.GroundRealTrace

/-! # Absolute numerical predicates on transported real functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundRealTrace

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b w : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {hk : GroundGeneric Q S H} {hs : forcingOrder Q S b}
  {x a q : hg.Extension ho.preorder} {x' a' q' : hk.Extension hs.preorder}

theorem window (hx : GroundRealTrace hg ho hk hs w x x')
    (ha : GroundRealTrace hg ho hk hs w a a') (hq : GroundRealTrace hg ho hk hs w q q')
    {N : M} (h : groundWindow (hg.embed ho w) x a q (hg.embed ho N)) :
    groundWindow (hk.embed hs w) x' a' q' (hk.embed hs N) := by
  let _ := hg.zfc ho
  let _ := hk.zfc hs
  obtain ⟨i,j,hNi,hij,hjw,hwin⟩ := h
  have hiw := (show functionOn q (hg.embed ho w) from ⟨_,hq.1⟩).domain hij
  obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hiw
  obtain ⟨j,hj0,rfl⟩ := (hg.belongs_embed_iff ho j w).mp hjw
  refine ⟨hk.embed hs i,hk.embed hs j,
    (hk.embed_subset hs N i).mpr ((hg.embed_subset ho N i).mp hNi),
    (hq.2.2 i hi0 j hj0).mp hij,(hk.embed_mem hs j w).mpr hj0,?_⟩
  intro k c d hik hkj hxc had
  have hkw := (show functionOn x' (hk.embed hs w) from ⟨_,hx.2.1⟩).domain hxc
  have hcw := hx.2.1.value hkw hxc
  have hdw := ha.2.1.value hkw had
  obtain ⟨k,hk0,rfl⟩ := (hk.belongs_embed_iff hs k w).mp hkw
  obtain ⟨c,hc0,rfl⟩ := (hk.belongs_embed_iff hs c w).mp hcw
  obtain ⟨d,hd0,rfl⟩ := (hk.belongs_embed_iff hs d w).mp hdw
  apply (hk.embed_subset hs c d).mpr
  apply (hg.embed_subset ho c d).mp
  exact hwin (hg.embed ho k) (hg.embed ho c) (hg.embed ho d)
    ((hg.embed_subset ho i k).mpr ((hk.embed_subset hs i k).mp hik))
    ((hg.embed_subset ho k j).mpr ((hk.embed_subset hs k j).mp hkj))
    ((hx.2.2 k hk0 c hc0).mpr hxc) ((ha.2.2 k hk0 d hd0).mpr had)

theorem gap_iff (hx : GroundRealTrace hg ho hk hs w x x')
    (ha : GroundRealTrace hg ho hk hs w a a') (hq : GroundRealTrace hg ho hk hs w q q') :
    groundGap (hg.embed ho w) x a q ↔ groundGap (hk.embed hs w) x' a' q' := by
  constructor
  · intro h N hN
    obtain ⟨n,hn,rfl⟩ := (hk.belongs_embed_iff hs N w).mp hN
    exact hx.window ha hq (h _ ((hg.embed_mem ho n w).mpr hn))
  · intro h N hN
    obtain ⟨n,hn,rfl⟩ := (hg.belongs_embed_iff ho N w).mp hN
    exact hx.symm.window ha.symm hq.symm (h _ ((hk.embed_mem hs n w).mpr hn))

theorem bairePlus (hq : GroundRealTrace hg ho hk hs w q q')
    (h : groundBairePlus (hg.embed ho w) q) : groundBairePlus (hk.embed hs w) q' := by
  let _ := hg.zfc ho
  let _ := hk.zfc hs
  refine ⟨hq.2.1,?_⟩
  intro i j hij
  have hi := (show functionOn q' (hk.embed hs w) from ⟨_,hq.2.1⟩).domain hij
  have hj := hq.2.1.value hi hij
  obtain ⟨i,hi0,rfl⟩ := (hk.belongs_embed_iff hs i w).mp hi
  obtain ⟨j,hj0,rfl⟩ := (hk.belongs_embed_iff hs j w).mp hj
  exact (hk.embed_subset hs i j).mpr ((hg.embed_subset ho i j).mp
    (h.2 _ _ ((hq.2.2 i hi0 j hj0).mpr hij)))

theorem bairePlus_iff (hq : GroundRealTrace hg ho hk hs w q q') :
    groundBairePlus (hg.embed ho w) q ↔ groundBairePlus (hk.embed hs w) q' :=
  ⟨hq.bairePlus,hq.symm.bairePlus⟩

theorem mono (hq : GroundRealTrace hg ho hk hs w q q')
    (h : groundUltraMono q) : groundUltraMono q' := by
  let _ := hg.zfc ho
  let _ := hk.zfc hs
  intro i j a b hij hia hjb
  have hi := (show functionOn q' (hk.embed hs w) from ⟨_,hq.2.1⟩).domain hia
  have hj := (show functionOn q' (hk.embed hs w) from ⟨_,hq.2.1⟩).domain hjb
  have ha := hq.2.1.value hi hia
  have hb := hq.2.1.value hj hjb
  obtain ⟨i,hi0,rfl⟩ := (hk.belongs_embed_iff hs i w).mp hi
  obtain ⟨j,hj0,rfl⟩ := (hk.belongs_embed_iff hs j w).mp hj
  obtain ⟨a,ha0,rfl⟩ := (hk.belongs_embed_iff hs a w).mp ha
  obtain ⟨b,hb0,rfl⟩ := (hk.belongs_embed_iff hs b w).mp hb
  exact (hk.embed_subset hs a b).mpr ((hg.embed_subset ho a b).mp
    (h _ _ _ _ ((hg.embed_mem ho i j).mpr ((hk.embed_mem hs i j).mp hij))
      ((hq.2.2 i hi0 a ha0).mpr hia) ((hq.2.2 j hj0 b hb0).mpr hjb)))

theorem mono_iff (hq : GroundRealTrace hg ho hk hs w q q') :
    groundUltraMono q ↔ groundUltraMono q' := ⟨hq.mono,hq.symm.mono⟩

theorem monPlus (hq : GroundRealTrace hg ho hk hs w q q')
    (h : groundMonPlus (hg.embed ho w) q) : groundMonPlus (hk.embed hs w) q' :=
  ⟨hq.2.1,hq.mono h.2.1,(hq.bairePlus ⟨h.1,h.2.2⟩).2⟩

theorem monPlus_iff (hq : GroundRealTrace hg ho hk hs w q q') :
    groundMonPlus (hg.embed ho w) q ↔ groundMonPlus (hk.embed hs w) q' :=
  ⟨hq.monPlus,hq.symm.monPlus⟩

end Michael.Internal.GroundRealTrace
