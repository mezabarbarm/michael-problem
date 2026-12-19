module

public import Michael.Forcing.GroundRelativeLaverGuards

/-!
# Guards valid only over a specific earlier condition

A bound proved in the earlier quotient need not hold below every
extension of t. The condition c below τ(t) securing that bound need
not belong to the hull. Keep c separately: the final relation reads
y at d only if d ≤ t and τ(d) ≤ c, without replacing t by a new
condition in the hull and without replacing y by a stronger label.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {P R S L Q Z U V p J σ τ π X T C w i j γ b B W H n : M}

def groundTaggedGuard (J c y t : M) : Prop :=
  ∃ z, graphAt J c z ∧ pairCode z y t

def groundTaggedGuardF {k : ℕ} (J c y t : Fin k) : Code k :=
  exQ (graphAtF J.castSucc c.castSucc (Fin.last k) ⊓
    pairCodeF (Fin.last k) y.castSucc t.castSucc)

theorem realize_groundTaggedGuard {k : ℕ} (J c y t : Fin k) (a : Empty → M) (u : Fin k → M) :
    (groundTaggedGuardF J c y t).Realize a u ↔ groundTaggedGuard (u J) (u c) (u y) (u t) := by
  simp only [groundTaggedGuardF,groundTaggedGuard,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

def groundTaggedGuards (S σ Z U J R τ : M) : Prop :=
  ∀ c y t, groundTaggedGuard J c y t → belongs y S ∧ belongs y U ∧ belongs t U ∧
    (∃ d, graphAt σ y d ∧ graphAt Z t d) ∧ ∃ u, graphAt τ t u ∧ graphAt R c u

def groundTaggedGuardPossible (R L V p J : M) : Prop :=
  ∀ a x, graphAt R a p → graphAt V a x →
    ∃ y t c, groundTaggedGuard J c y t ∧ graphAt L y x ∧ groundCompatible R a c

variable [M ⊨ ZFC.theory]

theorem groundTaggedGuardPossible.transport (h : groundTaggedGuardPossible R L V p J)
    (hg : groundTaggedGuards S σ Z U J R τ) (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hτ : GroundProjection τ Q Z P R) (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p) :
    ∃ q Y V', graphAt τ q p ∧ groundMasterOn Q Z U q ∧ isSubset Y S ∧ isSubset Y U ∧
      groundProjectedPredense Z σ Y q ∧ groundThread Q Z σ Y V' ∧
      (∀ y, belongs y Y → ∃ c t, groundTaggedGuard J c y t) ∧
      ∀ d y a, graphAt Z d q → graphAt V' d y → graphAt τ d a →
        (∃ c t, groundTaggedGuard J c y t ∧ graphAt Z d t ∧ graphAt R a c) ∧
          ∃ x, graphAt V a x ∧ graphAt L y x := by
  obtain ⟨D,hD⟩ := groundLocalRequest.relation P Q
    (exQ (exQ (groundTaggedGuardF 0 6 7 5 ⊓ (graphAtF 3 4 6 ⊓
      exQ (graphAtF 1 4 8 ⊓ graphAtF 2 7 8))))) ![J,V,L,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundTaggedGuard] at hD
  have hd : ∀ a t, graphAt D a t ↔ belongs a P ∧ belongs t Q ∧
    ∃ c y, groundTaggedGuard J c y t ∧ graphAt R a c ∧
      ∃ x, graphAt V a x ∧ graphAt L y x := hD
  obtain ⟨q,hqp,hq,hfirst⟩ := hadv p hp hm D (by
    constructor
    · intro a t hat
      obtain ⟨_,ht',c,y,hyt,hac,_⟩ := (hd a t).mp hat
      obtain ⟨_,_,htu,_,u,htu',hcu⟩ := hg c y t hyt
      exact ⟨htu,ht',u,htu',ho.2.2 _ _ _ hac hcu⟩
    · intro a hap
      obtain ⟨u,x,hua,hux⟩ := ht.decides hpre hap
      obtain ⟨y,t,c,hyt,hyx,d,hdu,hdc⟩ := h u x (ho.2.2 _ _ _ hua hap) hux
      obtain ⟨_,_,_,⟨_,_,hte⟩,_⟩ := hg c y t hyt
      exact ⟨d,t,ho.2.2 _ _ _ hdu hua,(hd d t).mpr
        ⟨(ho.2.1 _ _ hdu).1,(hz.2.1 _ _ hte).1,c,y,hyt,hdc,x,ht.2.2.1 _ _ _ hux hdu,hyx⟩⟩)
  obtain ⟨E,hE⟩ := groundLocalRequest.relation Q S
    (exQ (graphAtF 2 6 8 ⊓ (exQ (exQ (groundTaggedGuardF 0 9 7 10 ⊓
      (graphAtF 1 6 10 ⊓ graphAtF 5 8 9))) ⊓ exQ (graphAtF 3 8 9 ⊓ graphAtF 4 7 9))))
      ![J,Z,τ,V,L,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundTaggedGuard] at hE
  have he : ∀ d y, graphAt E d y ↔ belongs d Q ∧ belongs y S ∧
    ∃ a, graphAt τ d a ∧ (∃ c t, groundTaggedGuard J c y t ∧ graphAt Z d t ∧ graphAt R a c) ∧
      ∃ x, graphAt V a x ∧ graphAt L y x := hE
  have hreq : groundLocalRequest Z S σ U q E := by
    constructor
    · intro d y hdy
      obtain ⟨_,hy,_,_,⟨c,t,hyt,hdt,_⟩,_⟩ := (he d y).mp hdy
      obtain ⟨_,hyu,_,⟨e,hye,hte⟩,_⟩ := hg c y t hyt
      exact ⟨hyu,hy,e,hye,hz.2.2 _ _ _ hdt hte⟩
    · intro r hrq
      obtain ⟨d,a,k,t,hdr,hda,hak,hkt,hdt⟩ := hfirst r hrq
      obtain ⟨_,_,c,y,hyt,hkc,x,hkx,hyx⟩ := (hd k t).mp hkt
      exact ⟨d,y,hdr,(he d y).mpr ⟨(hz.2.1 _ _ hdr).1,(hg c y t hyt).1,
        a,hda,⟨c,t,hyt,hdt,ho.2.2 _ _ _ hak hkc⟩,x,ht.2.2.1 _ _ _ hkx hak,hyx⟩⟩
  obtain ⟨Y,V',hy,hys,hyu,hpre',ht',hc⟩ := hreq.thread hz
  refine ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',?_,?_⟩
  · intro y hy'
    obtain ⟨d,hdy⟩ := (hy y).mp hy'
    obtain ⟨_,_,_,_,⟨c,t,hyt,_⟩,_⟩ := (he d y).mp hdy
    exact ⟨c,t,hyt⟩
  · intro d y a hdq hdy hda
    obtain ⟨e,hde,hey⟩ := hc d y hdq hdy
    obtain ⟨_,_,k,hek,⟨c,t,hyt,het,hkc⟩,x,hkx,hyx⟩ := (he e y).mp hey
    have hak := hτ.mono hda hek hde
    exact ⟨⟨c,t,hyt,hz.2.2 _ _ _ hde het,ho.2.2 _ _ _ hak hkc⟩,
      x,ht.2.2.1 _ _ _ hkx hak,hyx⟩

/-- Every reading below q has both required bounds simultaneously. -/
theorem groundTaggedGuardPossible.advance (h : groundTaggedGuardPossible R L V p J)
    (hg : groundTaggedGuards S σ Z U J R τ) (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hσ : groundHistoryProjection σ S Q j) (hτ : groundHistoryProjection τ Q P i)
    (hτ' : GroundProjection τ Q Z P R) (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p)
    (hrow : ∀ c y t, groundTaggedGuard J c y t → ∃ z, belongs z H ∧ groundRowBelow L b B W n y z)
    (safe : M → M → Prop)
    (hsafe : ∀ c y t, groundTaggedGuard J c y t → ∀ d a, graphAt τ d a →
      graphAt Z d t → graphAt R a c → safe d y) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (∀ d y, graphAt V' d y → ∃ z, belongs z H ∧ groundRowBelow L b B W n y z) ∧
      (∀ d y, graphAt Z d q → graphAt V' d y → safe d y) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',hrange,hcone⟩ :=
    h.transport hg ho hz hτ' hadv hp hm ht hpre
  have hqQ := (show functionOn τ Q from ⟨P,hτ.1⟩).domain hqp
  refine ⟨q,V',⟨Q,Z,σ,Y,hQ,hσ,hqQ,hq,hys,hpre',ht',
      fun _ _ _ e => hyu _ (ht'.entry e).2⟩,hτ.2 _ _ hqp,?_,?_,?_⟩
  · intro d y hdy
    obtain ⟨c,t,hyt⟩ := hrange y (ht'.entry hdy).2
    exact hrow c y t hyt
  · intro d y hdq hdy
    obtain ⟨a,_,hda,_⟩ := hτ.1.2 d (hz.2.1 _ _ hdq).1
    obtain ⟨c,t,hyt,hdt,hac⟩ := (hcone d y a hdq hdy hda).1
    exact hsafe c y t hyt d a hda hdt hac
  · intro I A hA hv hv'
    apply groundLaverLocalStage.limit_link hS hQ hτ hqQ hA hv hv'
    intro d y a hdq hdy hda
    exact (hcone d y a hdq hdy hda).2

omit [M ⊨ ZFC.theory] in
/-- A different pair of witnesses may be chosen in each prefix generic. -/
theorem groundTaggedGuardPossible.of_generics [Countable M] (ho : preorderOn P R)
    (h : ∀ (G : Set M), GroundGeneric P R G → p ∈ G →
      ∀ a x, a ∈ G → graphAt V a x →
      ∃ y t c, groundTaggedGuard J c y t ∧ graphAt L y x ∧ c ∈ G) :
    groundTaggedGuardPossible R L V p J := by
  intro a x hap hax
  obtain ⟨G,hag,hg⟩ := exists_groundGeneric ho (ho.2.1 _ _ hap).1
  obtain ⟨y,t,c,hyt,hyx,hcg⟩ := h G hg (hg.upward hag hap) a x hag hax
  obtain ⟨d,_,hda,hdc⟩ := hg.directed hag hcg
  exact ⟨y,t,c,hyt,hyx,d,hda,hdc⟩

end Michael.Internal
