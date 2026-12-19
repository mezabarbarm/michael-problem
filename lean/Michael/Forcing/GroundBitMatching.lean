module

public import Michael.Forcing.GroundBitTests

/-!
# Agreement of two bit graphs from the same marked diagram

Only the first graph is required to have a master for its dense
decision tests. The second graph can be any chosen representative.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {P R Q S F w V W D i f g A B a b K κ I C T L β U E q X Y Z : M}

theorem groundRegular.same_of_dense (ha : groundRegular Q S A) (hb : groundRegular Q S B)
    (ho : preorderOn Q S)
    (hd : ∀ c, graphAt S c a → ∃ u, graphAt S u c ∧ (belongs u A ↔ belongs u B)) :
    ∀ r, graphAt S r a → (belongs r A ↔ belongs r B) := by
  intro r hr
  have aux {A B : M} (ha : groundRegular Q S A) (hb : groundRegular Q S B)
      (he : ∀ c, graphAt S c a → ∃ u, graphAt S u c ∧ (belongs u A ↔ belongs u B))
      (h : belongs r A) : belongs r B := by
    apply (hb.2 r).mpr
    refine ⟨ha.1.1 _ h,fun c hc => ?_⟩
    obtain ⟨u,hu,h'⟩ := he c (ho.2.2 _ _ _ hc hr)
    exact ⟨u,hu,h'.mp (ha.1.2 _ _ hu (ha.1.2 _ _ hc h))⟩
  exact ⟨aux ha hb hd,aux hb ha (fun c hc => by
    obtain ⟨u,hu,h'⟩ := hd c hc
    exact ⟨u,hu,h'.symm⟩)⟩

variable [M ⊨ ZFC.theory]

theorem groundPrefixStage.truncated_mono (h : groundPrefixStage P R T C w β Q S b F)
    {s d a c : M} (hs : graphAt F s a) (hd : graphAt F d c)
    (hle : groundHistoryLE T β s d) : graphAt S a c := by
  have hf : functionOn F P := ⟨Q,h.proj.graph⟩
  exact (h.relation.at_iff a c).mpr ⟨h.proj.graph.value (hf.domain hs) hs,
    h.proj.graph.value (hf.domain hd) hd,
    hle.restrict (fun _ h => h) (h.restrict.2 _ _ hs) (h.restrict.2 _ _ hd)⟩

theorem groundTwins.bit_agree (h : groundTwins L R f g q β)
    (hs : groundIndexSystem w Z K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hf : functionGraph f w P) (hg : functionGraph g w P)
    (hβ : belongs β κ) (hF : groundPrefixStage P R T C w β Q S b F)
    (hqa : graphAt F q a)
    (hv : groundBits Q S w V) (hw : groundBits Q S w W)
    (hm : groundMaster R U E q) (hu : surjectiveGraph f w U)
    (he : ∀ i, belongs i w → ∃ D, belongs D E ∧ groundBitTest P S F V i D)
    (hx : groundBitMarks w S F V f X Y) (hy : groundBitMarks w S F W g X Y) :
    groundBitAgree S a V W := by
  intro i A B hA hB
  have hi := hv.1.domain hA
  have hreg := hv.2 i A hA
  have hreg' := hw.2 i B hB
  obtain ⟨D,hd,hd'⟩ := he i hi
  apply hreg.same_of_dense hreg' hF.order.preorder
  intro c hca
  obtain ⟨r,hrq,hrc⟩ := hF.proj.lift hqa hca
  obtain ⟨d,hdu,hdd,s,hsr,hsd⟩ := hm D hd r hrq
  obtain ⟨m,hmi,hmd⟩ := hu.2 d hdu
  obtain ⟨d',_,hmd',_⟩ := hg.2 m hmi
  obtain ⟨u,_,hsu,_⟩ := hF.proj.graph.2 s (ho.2.1 _ _ hsr).1
  have hsd0 : groundHistoryLE T β s d := fun j hj =>
    ((hr.at_iff s d).mp hsd).2.2 j (hs.second.cardinal.1.1 _ hβ _ hj)
  have hsd1 := h.matching hs ht hh hr ho hl hf hg hβ m d d' s hmd hmd'
    (ho.2.2 _ _ _ hsr hrq) hsd0
  refine ⟨u,hF.proj.mono hsu hrc hsr,?_⟩
  rcases ((hd' d).mp hdd).2 with hyes | hno
  · have hyes' := (hy m d' hmd' i hi).1.mp ((hx m d hmd i hi).1.mpr hyes)
    obtain ⟨x,A',hdx,hA',hxA⟩ := hyes
    obtain ⟨y,B',hdy,hB',hyB⟩ := hyes'
    obtain rfl := hv.1.single hA hA'
    obtain rfl := hw.1.single hB hB'
    exact iff_of_true (hreg.1.2 _ _ (hF.proj.mono hsu hdx hsd) hxA)
      (hreg'.1.2 _ _ (hF.truncated_mono hsu hdy hsd1) hyB)
  · have hno' := (hy m d' hmd' i hi).2.mp ((hx m d hmd i hi).2.mpr hno)
    obtain ⟨x,A',hdx,hA',hxA⟩ := hno
    obtain ⟨y,B',hdy,hB',hyB⟩ := hno'
    obtain rfl := hv.1.single hA hA'
    obtain rfl := hw.1.single hB hB'
    exact iff_of_false (hxA u (hF.proj.mono hsu hdx hsd))
      (hyB u (hF.truncated_mono hsu hdy hsd1))

end Michael.Internal
