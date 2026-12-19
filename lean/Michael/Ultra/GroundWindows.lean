module

public import Michael.Ultra.GroundBaireBounds

/-! # Internal windows on finite words and on reals -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w t m f g q r x N K b : M}

def groundWindow (m t f q N : M) : Prop :=
  ∃ i j, isSubset N i ∧ graphAt q i j ∧ belongs j m ∧
    ∀ k a b, isSubset i k → isSubset k j → graphAt t k a → graphAt f k b → isSubset a b

def groundWindowF (m t f q N : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let u := fun k : Fin (n+2) => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  let k := (Fin.last (n+2)).castSucc.castSucc
  let a := (Fin.last (n+3)).castSucc
  let b := Fin.last (n+4)
  exQ (exQ (isSubsetF (l N) i ⊓ (graphAtF (l q) i j ⊓ (belongsF j (l m) ⊓
    allQ (allQ (allQ (impQ (isSubsetF (u i) k) (impQ (isSubsetF k (u j))
      (impQ (graphAtF (u (l t)) k a) (impQ (graphAtF (u (l f)) k b)
        (isSubsetF a b)))))))))))

theorem realize_groundWindow (m t f q N : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundWindowF m t f q N).Realize a v ↔
      groundWindow (v m) (v t) (v f) (v q) (v N) := by
  simp only [groundWindowF,groundWindow,exQ,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraAbove.cancel {A B : M} (h : groundUltraAbove f g)
    (h' : groundUltraAbove g t) (hg : functionGraph g A B)
    (ht : ∀ i a, graphAt t i a → belongs i A) : groundUltraAbove f t := by
  intro i a b hia hib
  obtain ⟨c,_,hic,_⟩ := hg.2 i (ht i a hia)
  exact fun z hz => h i c b hic hib z (h' i a c hia hic z hz)

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem groundUltraAbove.eventually (h : groundUltraAbove f g) (hw : omegaSet w) :
    groundEventuallyLE g f w := by
  obtain ⟨i,hi,_⟩ := hw.1.1
  exact ⟨i,hi,fun i _ _ => h i⟩

theorem ground_pair_envelope (hw : omegaSet w) (hf : functionGraph f w w)
    (hg : functionGraph g w w) : ∃ b, groundMonPlus w b ∧ groundUltraAbove b f ∧
      groundUltraAbove b g := by
  obtain ⟨A,ha⟩ := doubleton_exists f g
  obtain ⟨F,hF⟩ := doubleton_exists f f
  obtain ⟨G,hG⟩ := doubleton_exists g g
  have hA : groundFinite A w := by
    apply groundFinite.union hw (.singleton hw (singleton_iff.mpr hF))
      (.singleton hw (singleton_iff.mpr hG))
    intro x hx
    exact ((ha x).mp hx).imp (singleton_iff.mpr hF x).mpr (singleton_iff.mpr hG x).mpr
  obtain ⟨d,hd,h⟩ := ground_finite_baire_bound hw hA (by
    intro y hy
    rcases (ha y).mp hy with rfl|rfl
    · exact hf
    · exact hg)
  obtain ⟨b,hb,hbd⟩ := ground_monotone_envelope hw hd
  exact ⟨b,hb,hbd.cancel (h f ((ha f).mpr (.inl rfl))) hd
    (fun _ _ he => (show functionOn f w from ⟨w,hf⟩).domain he),
    hbd.cancel (h g ((ha g).mpr (.inr rfl))) hd
    (fun _ _ he => (show functionOn g w from ⟨w,hg⟩).domain he)⟩

theorem groundEventuallyLE.window (h : groundEventuallyLE x f w) (hw : omegaSet w)
    (hx : functionGraph x w w) (hq : functionGraph q w w) (hn : belongs N w) : groundWindow w x f q N := by
  obtain ⟨L,hL,hl⟩ := h
  obtain ⟨i,hi,hni,hli⟩ := hw.bound_step hn hL
  obtain ⟨j,hj,hij,_⟩ := hq.2 i hi
  refine ⟨i,j,hni,hij,hj,fun k a b hik _ hka hkb => ?_⟩
  have hk := (show functionOn x w from ⟨w,hx⟩).domain hka
  exact hl k hk (fun hkl => ground_not_self k
    ((hw.member_ordinal hk).1 L (hik L hli) k hkl)) a b hka hkb

theorem groundWindow.mono (h : groundWindow m t f q N) (hw : omegaSet w)
    (hm : belongs m w) (ht : functionGraph t m w) (hf : functionGraph f w w)
    (hr : functionGraph r w w) (hq : groundMonPlus w q) (hrq : groundUltraAbove q r)
    (hK : isSubset K N) (hfg : groundLeFrom f g N w) : groundWindow m t g r K := by
  obtain ⟨i,j,hni,hij,hjm,h⟩ := h
  have hi := (show functionOn q w from ⟨w,hq.1⟩).domain hij
  obtain ⟨u,hu,hiu,_⟩ := hr.2 i hi
  have huj := hrq i u j hiu hij
  have hum := (hw.member_ordinal hu).subset_mem (hw.member_ordinal (hq.1.value hi hij))
    (hw.member_ordinal hm) huj hjm
  refine ⟨i,u,fun z hz => hni z (hK z hz),hiu,hum,fun k a b hik hku hka hkb => ?_⟩
  have hk := hw.transitive m hm k ((show functionOn t m from ⟨w,ht⟩).domain hka)
  obtain ⟨c,_,hkc,_⟩ := hf.2 k hk
  exact fun z hz => hfg k hk (fun hkn => ground_not_self k (hik k (hni k hkn)))
    c b hkc hkb z (h k a c hik (fun d hd => huj d (hku d hd)) hka hkc z hz)

theorem groundWindow.extend (h : groundWindow m t f q N) (hw : omegaSet w)
    (hm : belongs m w) (ht : functionGraph t m w) (hx : functionGraph x w w)
    (htx : isSubset t x) : groundWindow w x f q N := by
  obtain ⟨i,j,hni,hij,hjm,h⟩ := h
  have hj := hw.transitive m hm j hjm
  refine ⟨i,j,hni,hij,hj,fun k a b hik hkj hka hkb => ?_⟩
  have hk := (show functionOn x w from ⟨w,hx⟩).domain hka
  have hkm := (hw.member_ordinal hk).subset_mem (hw.member_ordinal hj)
    (hw.member_ordinal hm) hkj hjm
  obtain ⟨c,_,hkc,_⟩ := ht.2 k hkm
  obtain rfl := hx.single hk hka (hkc.mono htx)
  exact h _ _ _ hik hkj hkc hkb

end Michael.Internal
