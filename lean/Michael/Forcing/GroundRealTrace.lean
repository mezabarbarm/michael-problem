module

public import Michael.Forcing.GroundLiftTrace
public import Michael.Model.GroundDelay

/-! # Equality of internal real functions between two generic extensions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b w X Y : M} {G H : Set M}

theorem GroundGeneric.embed_subset (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (A B : M) : isSubset (hg.embed ho A) (hg.embed ho B) ↔ isSubset A B := by
  constructor
  · intro h x hx
    exact (hg.embed_mem ho x B).mp (h _ ((hg.embed_mem ho x A).mpr hx))
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := (hg.belongs_embed_iff ho x A).mp hx
    exact (hg.embed_mem ho a B).mpr (h a ha)

theorem GroundGeneric.function_ext (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    {f g : hg.Extension ho.preorder}
    (hf : functionGraph f (hg.embed ho X) (hg.embed ho Y))
    (hfg : functionGraph g (hg.embed ho X) (hg.embed ho Y))
    (he : ∀ x, belongs x X → ∀ y, belongs y Y →
      (graphAt f (hg.embed ho x) (hg.embed ho y) ↔ graphAt g (hg.embed ho x) (hg.embed ho y))) :
    f = g := by
  let _ := hg.zfc ho
  apply (show functionOn f (hg.embed ho X) from ⟨_,hf⟩).ext ⟨_,hfg⟩
  intro x hx y
  obtain ⟨a,ha,rfl⟩ := (hg.belongs_embed_iff ho x X).mp hx
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := (hg.belongs_embed_iff ho y Y).mp
      (hf.value ((hg.embed_mem ho a X).mpr ha) h)
    exact (he a ha c hc).mp h
  · intro h
    obtain ⟨c,hc,rfl⟩ := (hg.belongs_embed_iff ho y Y).mp
      (hfg.value ((hg.embed_mem ho a X).mpr ha) h)
    exact (he a ha c hc).mpr h

def GroundRealTrace (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hq : GroundGeneric Q S H) (hs : forcingOrder Q S b) (w : M)
    (f : hg.Extension ho.preorder) (g : hq.Extension hs.preorder) : Prop :=
  functionGraph f (hg.embed ho w) (hg.embed ho w) ∧
  functionGraph g (hq.embed hs w) (hq.embed hs w) ∧
  ∀ i, belongs i w → ∀ j, belongs j w →
    (graphAt f (hg.embed ho i) (hg.embed ho j) ↔ graphAt g (hq.embed hs i) (hq.embed hs j))

namespace GroundRealTrace

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {hq : GroundGeneric Q S H} {hs : forcingOrder Q S b}
  {f f' : hg.Extension ho.preorder} {g g' : hq.Extension hs.preorder}

theorem symm (h : GroundRealTrace hg ho hq hs w f g) : GroundRealTrace hq hs hg ho w g f :=
  ⟨h.2.1,h.1,fun i hi j hj => (h.2.2 i hi j hj).symm⟩

theorem unique (h : GroundRealTrace hg ho hq hs w f g)
    (h' : GroundRealTrace hg ho hq hs w f g') : g = g' :=
  hq.function_ext hs h.2.1 h'.2.1
    (fun i hi j hj => (h.2.2 i hi j hj).symm.trans (h'.2.2 i hi j hj))

theorem leFrom (h : GroundRealTrace hg ho hq hs w f g)
    (h' : GroundRealTrace hg ho hq hs w f' g') {N : M}
    (hle : groundLeFrom f f' (hg.embed ho N) (hg.embed ho w)) :
    groundLeFrom g g' (hq.embed hs N) (hq.embed hs w) := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  intro i hi hin a b hia hib
  obtain ⟨i,hi0,rfl⟩ := (hq.belongs_embed_iff hs i w).mp hi
  obtain ⟨a,ha0,rfl⟩ := (hq.belongs_embed_iff hs a w).mp
    (h.2.1.value ((hq.embed_mem hs i w).mpr hi0) hia)
  obtain ⟨b,hb0,rfl⟩ := (hq.belongs_embed_iff hs b w).mp
    (h'.2.1.value ((hq.embed_mem hs i w).mpr hi0) hib)
  apply (hq.embed_subset hs a b).mpr
  apply (hg.embed_subset ho a b).mp
  apply hle (hg.embed ho i) ((hg.embed_mem ho i w).mpr hi0)
    (fun e => hin ((hq.embed_mem hs i N).mpr ((hg.embed_mem ho i N).mp e)))
  · exact (h.2.2 i hi0 a ha0).mpr hia
  · exact (h'.2.2 i hi0 b hb0).mpr hib

theorem eventually_iff (h : GroundRealTrace hg ho hq hs w f g)
    (h' : GroundRealTrace hg ho hq hs w f' g') :
    groundEventuallyLE f f' (hg.embed ho w) ↔ groundEventuallyLE g g' (hq.embed hs w) := by
  constructor
  · rintro ⟨N,hN,hle⟩
    obtain ⟨n,hn,rfl⟩ := (hg.belongs_embed_iff ho N w).mp hN
    exact ⟨hq.embed hs n,(hq.embed_mem hs n w).mpr hn,h.leFrom h' hle⟩
  · rintro ⟨N,hN,hle⟩
    obtain ⟨n,hn,rfl⟩ := (hq.belongs_embed_iff hs N w).mp hN
    exact ⟨hg.embed ho n,(hg.embed_mem ho n w).mpr hn,h.symm.leFrom h'.symm hle⟩

end GroundRealTrace

theorem GroundProjection.lift_real {F : M} (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b)
    (hg : GroundGeneric P R G)
    {f : (hg.project ho.preorder hf).Extension hs.preorder}
    (hreal : functionGraph f ((hg.project ho.preorder hf).embed hs w)
      ((hg.project ho.preorder hf).embed hs w)) :
    ∃! g, GroundRealTrace (hg.project ho.preorder hf) hs hg ho w f g := by
  let hq := hg.project ho.preorder hf
  obtain ⟨D,hD,_⟩ := ground_product w w
  obtain ⟨a,rfl⟩ := hq.interpret_surjective hs.preorder f
  obtain ⟨z,hz⟩ := hf.lift_function ho hs hD a
  obtain ⟨hzf,hze⟩ := hz hg hreal
  have htrace : GroundRealTrace hq hs hg ho w (hq.interpret hs.preorder a)
      (hg.interpret ho.preorder z) := ⟨hreal,hzf,fun i hi j hj => (hze i hi j hj).symm⟩
  exact ⟨_,htrace,fun _ h => h.unique htrace⟩

end Michael.Internal
