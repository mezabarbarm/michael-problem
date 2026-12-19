module

public import Michael.Model.GroundDelay
public import Michael.Ultra.GroundEntries

/-!
# The finite row test for the slow compact family

The interval, word, maximum and all quantifiers below live in the
given structure, including when its natural numbers are nonstandard.
Only the estimate on the previous blocks is needed; the bound need not
be their least upper bound. No genericity or continuum hypothesis enters.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {w i l m r t a q f v y N : M}

/-- The output is the running maximum of the concatenated function. -/
def groundSlowPeak (v y : M) : Prop :=
  ∀ k b, graphAt y k b →
    (∀ j c, isSubset j k → graphAt v j c → isSubset c b) ∧
    ∃ j, isSubset j k ∧ graphAt v j b

/-- On the block [l,m) the selected word agrees with the concatenation.
Values to the left are bounded by r, uniformly in the earlier choices. -/
def groundSlowBlock (l m r t v : M) : Prop :=
  (∀ j b, belongs j l → graphAt v j b → isSubset b r) ∧
  ∀ j b, isSubset l j → belongs j m → graphAt v j b → graphAt t j b

/-- One word of the manuscript's finite row test. -/
def groundSlowTest (l m r t a q : M) : Prop :=
  ∃ n j, isSubset l n ∧ belongs n m ∧ graphAt q n j ∧ belongs j m ∧
    ∀ k z c, isSubset n k → isSubset k j → graphAt t k z →
      graphAt a k c → isSubset z c ∧ isSubset r c

theorem groundSlowPeak.above (h : groundSlowPeak v y) : groundUltraAbove y v :=
  fun i a b hia hib => (h i b hib).1 i a (fun _ e => e) hia

theorem groundSlowBlock.dominates (hb : groundSlowBlock l m r t v)
    (hp : groundSlowPeak v y) (ht : groundUltraAbove t f)
    (hv : functionGraph v w w) (hi : belongs i w) (hli : isSubset l i) (him : belongs i m)
    {b c : M} (hfi : graphAt f i b) (hyi : graphAt y i c) : isSubset b c := by
  obtain ⟨d,_,hid,_⟩ := hv.2 i hi
  exact fun x hx => hp.above i d c hid hyi x (ht i b d hfi (hb.2 i d hli him hid) x hx)

variable [M ⊨ ZFC.theory]

theorem groundSlowPeak.mono (h : groundSlowPeak v y) (hw : omegaSet w)
    (hy : functionGraph y w w) : groundUltraMono y := by
  intro i j b c hij hib hjc
  obtain ⟨p,hpi,hpb⟩ := (h i b hib).2
  have hj := (show functionOn y w from ⟨w,hy⟩).domain hjc
  exact (h j c hjc).1 p b (fun x hx => (hw.member_ordinal hj).1 i hij x (hpi x hx)) hpb

/-- The selector's window implies the row test as soon as the same
threshold handles the earlier values, left endpoint, and f ≤* a. -/
theorem groundWindow.slow_test (h : groundWindow m t f q N)
    (hw : omegaSet w) (hm : belongs m w) (hl : isSubset l N) (hr : isSubset r N)
    (hf : functionGraph f w w)
    (ha : groundMonPlus w a) (hfa : groundLeFrom f a N w) (hq : groundBairePlus w q) :
    groundSlowTest l m r t a q := by
  obtain ⟨n,j,hNn,hnj,hjm,hW⟩ := h
  have hn := (show functionOn q w from ⟨w,hq.1⟩).domain hnj
  have hj := hw.transitive m hm j hjm
  have hnm := (hw.member_ordinal hn).subset_mem (hw.member_ordinal hj)
    (hw.member_ordinal hm) (hq.2 n j hnj) hjm
  refine ⟨n,j,(fun x hx => hNn x (hl x hx)),hnm,hnj,hjm,?_⟩
  intro k b c hnk hkj htk hak
  have hk := (show functionOn a w from ⟨w,ha.1⟩).domain hak
  have hNk : isSubset N k := fun x hx => hnk x (hNn x hx)
  obtain ⟨d,_,hfk,_⟩ := hf.2 k hk
  exact ⟨fun x hx => hfa k hk (fun e => ground_not_self k (hNk k e)) d c hfk hak x
    (hW k b d hnk hkj htk hfk x hx),fun x hx => ha.2.2 k c hak x (hNk x (hr x hx))⟩

/-- A successful test for the selected word bounds the entire running
maximum on the same window, not just its values contributed by this block. -/
theorem groundSlowTest.window (h : groundSlowTest l m r t a q)
    (hw : omegaSet w) (hl : belongs l w) (hm : belongs m w)
    (ht : functionGraph t m w) (hmono : groundUltraMono t)
    (hv : functionGraph v w w) (hy : functionGraph y w w)
    (hp : groundSlowPeak v y) (hb : groundSlowBlock l m r t v)
    (hNl : isSubset N l) : groundWindow w y a q N := by
  obtain ⟨n,j,hln,_,hnj,hjm,hW⟩ := h
  have hj := hw.transitive m hm j hjm
  refine ⟨n,j,(fun z hz => hln z (hNl z hz)),hnj,hj,?_⟩
  intro k b c hnk hkj hyk hak
  obtain ⟨p,hpk,hvp⟩ := (hp k b hyk).2
  have hpw := (show functionOn v w from ⟨w,hv⟩).domain hvp
  have hk := (show functionOn y w from ⟨w,hy⟩).domain hyk
  have hkm := (hw.member_ordinal hk).subset_mem (hw.member_ordinal hj)
    (hw.member_ordinal hm) hkj hjm
  obtain ⟨z,_,hkz,_⟩ := ht.2 k hkm
  obtain ⟨hzc,hrc⟩ := hW k z c hnk hkj hkz hak
  by_cases hpl : belongs p l
  · exact fun x hx => hrc x (hb.1 p b hpl hvp x hx)
  have hlp : isSubset l p := by
    rcases ground_ordinal_compare (hw.member_ordinal hl) (hw.member_ordinal hpw) with e|rfl|e
    · exact (hw.member_ordinal hpw).1 l e
    · exact fun _ h => h
    · exact (hpl e).elim
  have hpm := (hw.member_ordinal hpw).subset_mem (hw.member_ordinal hk)
    (hw.member_ordinal hm) hpk hkm
  have hpb := hb.2 p b hlp hpm hvp
  rcases ((hw.member_ordinal hpw).subset_iff_le (hw.member_ordinal hk)).mp hpk with hlt|rfl
  · exact fun x hx => hzc x (hmono p k b z hlt hpb hkz x hx)
  · obtain rfl := ht.single hkm hpb hkz
    exact hzc

end Michael.Internal
