module

public import Michael.Forcing.GroundRelativeLaverPredensityStep

/-!
# Carrying a condition that controls the next interpretation

A label y in the full order can have a distinguished interpretation,
read at the next cut. Its restriction σ(y) need not force this word
to stay in the slalom: we may only have a stronger condition t ≤ σ(y)
that does. Replacing y by a lift of t could change the distinguished
word. Instead we keep y unchanged and tag it by t until the new reading
relation has been constructed below t.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {P R S L Q Z U V p J σ τ π X T C w i j γ b B W H n : M}

def groundLaverGuards (S σ Z U J : M) : Prop :=
  ∀ y t, graphAt J y t → belongs y S ∧ belongs y U ∧ belongs t U ∧
    ∃ d, graphAt σ y d ∧ graphAt Z t d

def groundGuardPossible (R L V p J τ : M) : Prop :=
  ∀ a x, graphAt R a p → graphAt V a x →
    ∃ y t c, graphAt J y t ∧ graphAt L y x ∧ graphAt τ t c ∧ groundCompatible R a c

variable [M ⊨ ZFC.theory]

theorem groundGuardPossible.transport (h : groundGuardPossible R L V p J τ)
    (hg : groundLaverGuards S σ Z U J) (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hτ : GroundProjection τ Q Z P R) (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p) :
    ∃ q Y V', graphAt τ q p ∧ groundMasterOn Q Z U q ∧ isSubset Y S ∧ isSubset Y U ∧
      groundProjectedPredense Z σ Y q ∧ groundThread Q Z σ Y V' ∧
      (∀ y, belongs y Y → ∃ t, graphAt J y t) ∧
      ∀ d y a, graphAt Z d q → graphAt V' d y → graphAt τ d a →
        (∃ t, graphAt J y t ∧ graphAt Z d t) ∧ ∃ x, graphAt V a x ∧ graphAt L y x := by
  obtain ⟨D,hD⟩ := groundLocalRequest.relation P Q
    (exQ (graphAtF 0 7 6 ⊓ exQ (graphAtF 1 5 8 ⊓ graphAtF 2 7 8)) ⊓
      exQ (graphAtF 3 6 7 ⊓ graphAtF 4 5 7)) ![J,V,L,τ,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD
  have hd : ∀ a t, graphAt D a t ↔ belongs a P ∧ belongs t Q ∧
    (∃ y, graphAt J y t ∧ ∃ x, graphAt V a x ∧ graphAt L y x) ∧
      ∃ c, graphAt τ t c ∧ graphAt R a c := hD
  obtain ⟨q,hqp,hq,hfirst⟩ := hadv p hp hm D (by
    constructor
    · intro a t hat
      obtain ⟨_,ht',⟨y,hyt,_⟩,he⟩ := (hd a t).mp hat
      exact ⟨(hg y t hyt).2.2.1,ht',he⟩
    · intro a hap
      obtain ⟨u,x,hua,hux⟩ := ht.decides hpre hap
      obtain ⟨y,t,c,hyt,hyx,htc,d,hdu,hdc⟩ := h u x (ho.2.2 _ _ _ hua hap) hux
      have htQ := (show functionOn τ Q from ⟨P,hτ.graph⟩).domain htc
      exact ⟨d,t,ho.2.2 _ _ _ hdu hua,(hd d t).mpr
        ⟨(ho.2.1 _ _ hdu).1,htQ,⟨y,hyt,x,ht.2.2.1 _ _ _ hux hdu,hyx⟩,c,htc,hdc⟩⟩)
  obtain ⟨E,hE⟩ := groundLocalRequest.relation Q S
    (exQ (graphAtF 0 6 7 ⊓ graphAtF 1 5 7) ⊓
      exQ (graphAtF 2 5 7 ⊓ exQ (graphAtF 3 7 8 ⊓ graphAtF 4 6 8))) ![J,Z,τ,V,L]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hE
  have he : ∀ d y, graphAt E d y ↔ belongs d Q ∧ belongs y S ∧
    (∃ t, graphAt J y t ∧ graphAt Z d t) ∧ ∃ a, graphAt τ d a ∧
      ∃ x, graphAt V a x ∧ graphAt L y x := hE
  have hreq : groundLocalRequest Z S σ U q E := by
    constructor
    · intro d y hdy
      obtain ⟨_,hy,⟨t,hyt,hdt⟩,_⟩ := (he d y).mp hdy
      obtain ⟨_,hyu,_,e,hye,hte⟩ := hg y t hyt
      exact ⟨hyu,hy,e,hye,hz.2.2 _ _ _ hdt hte⟩
    · intro r hrq
      obtain ⟨d,a,c,t,hdr,hda,hac,hct,hdt⟩ := hfirst r hrq
      obtain ⟨_,_,⟨y,hyt,x,hcx,hyx⟩,_⟩ := (hd c t).mp hct
      exact ⟨d,y,hdr,(he d y).mpr ⟨(hz.2.1 _ _ hdr).1,(hg y t hyt).1,
        ⟨t,hyt,hdt⟩,a,hda,x,ht.2.2.1 _ _ _ hcx hac,hyx⟩⟩
  obtain ⟨Y,V',hy,hys,hyu,hpre',ht',hc⟩ := hreq.thread hz
  refine ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',?_,?_⟩
  · intro y hy'
    obtain ⟨d,hdy⟩ := (hy y).mp hy'
    obtain ⟨_,_,⟨t,hyt,_⟩,_⟩ := (he d y).mp hdy
    exact ⟨t,hyt⟩
  · intro d y a hdq hdy hda
    obtain ⟨e,hde,hey⟩ := hc d y hdq hdy
    obtain ⟨_,_,⟨t,hyt,het⟩,c,hec,x,hcx,hyx⟩ := (he e y).mp hey
    exact ⟨⟨t,hyt,hz.2.2 _ _ _ hde het⟩,x,ht.2.2.1 _ _ _ hcx (hτ.mono hda hec hde),hyx⟩

/-- The assertion protected by a guard is arbitrary. In particular it
can concern every future row of a word, and need not belong to U. -/
theorem groundGuardPossible.advance (h : groundGuardPossible R L V p J τ)
    (hg : groundLaverGuards S σ Z U J) (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hσ : groundHistoryProjection σ S Q j) (hτ : groundHistoryProjection τ Q P i)
    (hτ' : GroundProjection τ Q Z P R) (hadv : groundLocalAdvance P R Q Z τ U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p)
    (hrow : ∀ y t, graphAt J y t → ∃ z, belongs z H ∧ groundRowBelow L b B W n y z)
    (safe : Set M → M → Prop)
    (hsafe : ∀ y t, graphAt J y t → ∀ G, GroundGeneric Q Z G → t ∈ G → safe G y) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (∀ d y, graphAt V' d y → ∃ z, belongs z H ∧ groundRowBelow L b B W n y z) ∧
      (∀ G, GroundGeneric Q Z G → q ∈ G → ∀ d y, d ∈ G → graphAt V' d y → safe G y) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',hrange,hcone⟩ :=
    h.transport hg ho hz hτ' hadv hp hm ht hpre
  have hqQ := (show functionOn τ Q from ⟨P,hτ.1⟩).domain hqp
  refine ⟨q,V',⟨Q,Z,σ,Y,hQ,hσ,hqQ,hq,hys,hpre',ht',
      fun _ _ _ e => hyu _ (ht'.entry e).2⟩,hτ.2 _ _ hqp,?_,?_,?_⟩
  · intro d y hdy
    obtain ⟨t,hyt⟩ := hrange y (ht'.entry hdy).2
    exact hrow y t hyt
  · intro G hG hqG d y hdG hdy
    obtain ⟨e,heG,hed,heq⟩ := hG.directed hdG hqG
    obtain ⟨a,_,hea,_⟩ := hτ.1.2 e (hz.2.1 _ _ hed).1
    obtain ⟨t,hyt,het⟩ := (hcone e y a heq (ht'.2.2.1 _ _ _ hdy hed) hea).1
    exact hsafe y t hyt G hG (hG.upward heG het)
  · intro I A hA hv hv'
    apply groundLaverLocalStage.limit_link hS hQ hτ hqQ hA hv hv'
    intro d y a hdq hdy hda
    exact (hcone d y a hdq hdy hda).2

/-- A different pair of witnesses may be chosen in each prefix generic. -/
theorem groundGuardPossible.of_generics [Countable M] (ho : preorderOn P R)
    (h : ∀ (G : Set M), GroundGeneric P R G → p ∈ G →
      ∀ a x, a ∈ G → graphAt V a x →
      ∃ y t c, graphAt J y t ∧ graphAt L y x ∧ graphAt τ t c ∧ c ∈ G) :
    groundGuardPossible R L V p J τ := by
  intro a x hap hax
  obtain ⟨G,hag,hg⟩ := exists_groundGeneric ho (ho.2.1 _ _ hap).1
  obtain ⟨y,t,c,hyt,hyx,htc,hcg⟩ := h G hg (hg.upward hag hap) a x hag hax
  obtain ⟨d,_,hda,hdc⟩ := hg.directed hag hcg
  exact ⟨y,t,c,hyt,hyx,htc,d,hda,hdc⟩

end Michael.Internal
