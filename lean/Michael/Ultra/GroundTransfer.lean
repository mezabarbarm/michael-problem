module

public import Michael.Ultra.GroundStretch

/-!
# Transfer of a solution on the finite length of its entry

Only digits below the row length m matter. A stretched family that
realizes the same set of prefixes transfers to every family bounded
by its common tail on that finite segment.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w l G H P y x g u q m b t N R Ω e D : M}

def groundAboveOn (m y g : M) : Prop :=
  ∀ i a b, belongs i m → graphAt g i a → graphAt y i b → isSubset a b

def groundAboveOnF (m y g : Fin n) : Code n :=
  let l := fun x : Fin n => x.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc
  let b := Fin.last (n+2)
  allQ (allQ (allQ (impQ (belongsF i (l m)) (impQ (graphAtF (l g) i a)
    (impQ (graphAtF (l y) i b) (isSubsetF a b))))))

theorem realize_groundAboveOn (m y g : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundAboveOnF m y g).Realize e z ↔ groundAboveOn (z m) (z y) (z g) := by
  simp only [groundAboveOnF,groundAboveOn,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_isSubset,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem groundAboveOn.trans (hy : groundAboveOn m y x) (hx : groundAboveOn m x g)
    (hm : isSubset m w) (hf : functionGraph x w w) : groundAboveOn m y g := by
  intro i a b hi ha hb
  obtain ⟨c,_,hc,_⟩ := hf.2 i (hm i hi)
  exact fun z hz => hy i c b hi hc hb z (hx i a c hi ha hc z hz)

theorem groundWindow.shorten (h : groundWindow m t b y N) (hw : omegaSet w)
    (hm : belongs m w) (hy : groundMonPlus w y) (hq : functionGraph q w w)
    (hle : groundAboveOn m y q) : groundWindow m t b q N := by
  obtain ⟨i,j,hNi,hij,hj,hwin⟩ := h
  have hi := (show functionOn y w from ⟨w,hy.1⟩).domain hij
  have hjo := hw.member_ordinal (hy.1.value hi hij)
  have him := (hw.member_ordinal hi).subset_mem hjo (hw.member_ordinal hm) (hy.2.2 i j hij) hj
  obtain ⟨z,hz,hiz,_⟩ := hq.2 i hi
  have hzj := hle i z j him hiz hij
  refine ⟨i,z,hNi,hiz,(hw.member_ordinal hz).subset_mem hjo (hw.member_ordinal hm) hzj hj,?_⟩
  exact fun k a c hik hkz => hwin k a c hik (fun p hp => hzj p (hkz p hp))

theorem groundDesignated.transfer (h : groundDesignated t u l)
    (ht : functionGraph t m w) (hu : functionGraph u w w)
    (hg : functionGraph g w w) (hp : samePrefix u g l)
    (htail : groundSameTail u y l) (hle : groundAboveOn m y g) :
    groundDesignated t g l := by
  refine ⟨?_,fun i a hi ha => (hp i hi a).mp (h.2 i a hi ha)⟩
  intro i a b ha hb
  have hi := (show functionOn g w from ⟨w,hg⟩).domain ha
  by_cases hil : belongs i l
  · exact h.1 i a b ((hp i hil a).mpr ha) hb
  obtain ⟨z,_,hz,_⟩ := hu.2 i hi
  have him := (show functionOn t m from ⟨w,ht⟩).domain hb
  exact fun p hp => h.1 i z b hz hb p (hle i a z him ha (htail i z hil hz) p hp)

theorem groundUltraSolved.transfer (h : groundUltraSolved Ω w b R N l y H e)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hp : pairCode e m D)
    (hy : groundMonPlus w y) (hq : functionGraph q w w) (hq' : groundAboveOn m y q)
    (hg : ∀ g, belongs g G → functionGraph g w w)
    (hle : ∀ g, belongs g G → groundAboveOn m y g)
    (hu : ∀ u, belongs u H → functionGraph u w w ∧ groundSameTail u y l)
    (him : ∀ g, belongs g G → ∃ u, belongs u H ∧ samePrefix u g l)
    (honto : ∀ u, belongs u H → ∃ g, belongs g G ∧ samePrefix u g l) :
    groundUltraSolved Ω w b R N l q G e := by
  obtain ⟨he,i,A,hp',hN,hl,hr,ht,ht'⟩ := h
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  have hrow := hΩ.row he hp
  have tr (t : M) (ht : belongs t D) (u : M) (hU : belongs u H)
      (hdes : groundDesignated t u l) (g : M) (hG : belongs g G) (hs : samePrefix u g l) :=
    hdes.transfer (hrow.2.2.2.2 t ht).1 (hu u hU).1 (hg g hG) hs (hu u hU).2 (hle g hG)
  refine ⟨he,m,D,hp,hN,hl,?_,?_,?_⟩
  · intro r hr' S f hcode
    have h := hr r hr' S f hcode
    refine ⟨h.1,fun hf i A hp' t ht hst => ?_⟩
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact (h.2 hf m D hp t ht hst).shorten hw hrow.1 hy hq hq'
  · intro g hG
    obtain ⟨u,hU,hs⟩ := him g hG
    obtain ⟨t,hT,hdes⟩ := ht u hU
    exact ⟨t,hT,tr t hT u hU hdes g hG hs⟩
  · intro t hT
    rcases ht' t hT with hwin|⟨u,hU,hdes⟩
    · exact .inl (hwin.shorten hw hrow.1 hy hq hq')
    obtain ⟨g,hG,hs⟩ := honto u hU
    exact .inr ⟨g,hG,tr t hT u hU hdes g hG hs⟩

end Michael.Internal
