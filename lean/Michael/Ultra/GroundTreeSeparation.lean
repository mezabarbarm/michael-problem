module

public import Michael.Ultra.GroundTreeOrder
public import Michael.Ultra.GroundDomination
public import Michael.Iteration.Iterand
public import Michael.Forcing.GroundHistoryUnion

/-!
# Separativity of the internal ultrafilter tree order

When a missing node is a strict prefix of the other stem, freeness
allows a successor incompatible with that stem.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U L w P R s t S T A : M}

omit [M ⊨ ZFC.theory] in
theorem freeOn.avoid_one (hu : freeOn Ω U) (ha : belongs A U) (d : M) :
    ∃ e, belongs e A ∧ e ≠ d := by
  by_contra! h
  obtain ⟨e,he⟩ : ∃ e, belongs e A := by
    by_contra hn
    exact hu.1.proper A (fun e he => hn ⟨e,he⟩) ha
  apply hu.2 d A _ ha
  exact fun x => ⟨h x,fun hd => hd.symm ▸ (h e he ▸ he : belongs d A)⟩

theorem groundUltraTree.separate (hs : groundUltraTree Ω w L U s S)
    (ht : groundUltraTree Ω w L U t T) (hw : omegaSet w) (hu : freeOn Ω U)
    (h : ¬isSubset S T) :
    ∃ u, belongs u S ∧ ∀ z, belongs z T → ¬ isSubset u z := by
  obtain ⟨x,hx,hxt⟩ : ∃ x, belongs x S ∧ ¬ belongs x T := by
    by_contra! hn
    exact h hn
  by_cases he : ∃ z, belongs z T ∧ isSubset x z
  · obtain ⟨z,hz,hxz⟩ := he
    obtain ⟨i,hi,hxf⟩ := (hs.2 x hx).2.1.1
    obtain ⟨j,hj,htf⟩ := (ht.2 t ht.1).2.1.1
    obtain ⟨k,_,hzf⟩ := (ht.2 z hz).2.1.1
    have hij : belongs i j := by
      by_contra hn
      have hji : isSubset j i := by
        rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal hj) with h|rfl|h
        · exact (hn h).elim
        · exact fun _ => id
        · exact (hw.member_ordinal hi).1 j h
      have htz : groundRestriction t z j := ⟨⟨Ω,htf⟩,(ht.2 z hz).1⟩
      have hxz' : groundRestriction x z i := ⟨⟨Ω,hxf⟩,hxz⟩
      have htx := htz.nested hxz' (show functionOn z k from ⟨Ω,hzf⟩) hji
      exact hxt ((ht.2 z hz).2.2.1 x ⟨i,hi,hxf⟩ htx.2 hxz)
    obtain ⟨d,_,hd,_⟩ := htf.2 i hij
    obtain ⟨A,ha,hA⟩ := (hs.2 x hx).2.2.2
    obtain ⟨e,he,hed⟩ := hu.avoid_one ha d
    obtain ⟨u,⟨i',_,hxf',_,_,_,hue⟩,huS⟩ := hA e he
    obtain rfl := hxf.domain_unique hxf'
    refine ⟨u,huS,fun y hy huy => ?_⟩
    obtain ⟨n,_,hyf⟩ := (ht.2 y hy).2.1.1
    exact hed ((show functionOn y n from ⟨Ω,hyf⟩).single
      (hue.mono huy) (hd.mono (ht.2 y hy).1))
  · exact ⟨x,hx,fun z hz hxz => he ⟨z,hz,hxz⟩⟩

theorem groundUltraTrees.separative (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (hw : omegaSet w) (hu : freeOn Ω U) :
    separativeOn P R := by
  intro S T hs ht h
  obtain ⟨s,hS⟩ := (hp S).mp hs
  obtain ⟨t,hT⟩ := (hp T).mp ht
  obtain ⟨u,hus,hsep⟩ := hS.separate hT hw hu (fun he => h ((hr.at_iff S T).mpr ⟨hs,ht,he⟩))
  obtain ⟨D,hD,hds,hd⟩ := hS.prune hus
  have hdp := (hp D).mpr ⟨u,hD⟩
  refine ⟨D,hdp,(hr.at_iff D S).mpr ⟨hdp,hs,hds⟩,fun W hw hwd hwt => ?_⟩
  obtain ⟨z,hz⟩ := (hp W).mp hw
  exact hsep z (((hr.at_iff W T).mp hwt).2.2 z hz.1)
    ((hd z).mp (((hr.at_iff W D).mp hwd).2.2 z hz.1)).2

end Michael.Internal
