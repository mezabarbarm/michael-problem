module

public import Michael.Forcing.GroundRelativeLaverPredensityWord
public import Michael.Forcing.GroundRelativeLaverPredensityAlphabet
public import Michael.Forcing.GroundRelativeLaverPredensityStep
public import Michael.Forcing.GroundFactorLaver

/-!
# Interpreting a table in the actual prefix extension

Below any active label, the prefix extension internally constructs an
interpretation for the quotient. If the nth letter of some such word
is allowed by the old list at n, we recover the projected decision needed
for the simultaneous advance. No word is assumed to be a ground word.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {x a t V X n H : M} {G : Set M} {hg : GroundGeneric P R G}
variable {ho : forcingOrder P R t} {Q' Z' : hg.Extension ho.preorder}

theorem GroundFactor.word (f : GroundFactor hg ho π S L Q' Z')
    (ht : groundDecisionTable L b w B W) (hw : omegaSet w)
    (hx : belongs (hg.embed ho x) Q') (hxb : graphAt L x b) :
    ∃ v, groundRowWord (hg.embed ho w) Z' (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho x) v := by
  let _ := hg.zfc ho
  exact (f.table ht).word (hg.embed_omega ho hw) f.preorder (f.up hx hxb)

theorem GroundFactor.word_letter (f : GroundFactor hg ho π S L Q' Z')
    (hw : omegaSet w) (hn : belongs n w)
    {v : hg.Extension ho.preorder}
    (hv : groundRowWord (hg.embed ho w) Z' (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho x) v) :
    ∃ r c y, graphAt L r x ∧ graphAt π r c ∧ c ∈ G ∧
      graphAt v (hg.embed ho n) (hg.embed ho y) ∧ groundDecision L b B W n r y := by
  let _ := hg.zfc ho
  have hn' := (hg.embed_mem ho n w).mpr hn
  obtain ⟨y,hy,hny,_⟩ := hv.1.2 _ hn'
  obtain ⟨z,_,rfl⟩ := (hg.belongs_embed_iff ho y B).mp hy
  obtain ⟨r,hrx,hr⟩ := hv.letter (hg.embed_omega ho hw) hn' hny
  obtain ⟨d,c,hdc,hcg,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hrx).1
  exact ⟨d,c,z,f.down hrx,hdc,hcg,hny,(f.decision_iff.mp hr).2⟩

theorem groundRowPossible.of_interpretations [Countable M]
    (hw : omegaSet w) (hn : belongs n w)
    (hl : preorderOn S L) (hπ : GroundProjection π S L P R) (ho : forcingOrder P R t)
    (hu : ∀ r y, groundDecision L b B W n r y → belongs y U)
    (h : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∀ Q' Z', GroundFactor hg ho π S L Q' Z' →
      ∀ a x, a ∈ G → graphAt V a x → ∃ v,
        groundRowWord (hg.embed ho w) Z' (hg.embed ho b)
          (hg.embed ho B) (hg.embed ho W) (hg.embed ho x) v ∧
        ∀ y, graphAt v (hg.embed ho n) y → belongs y (hg.embed ho H)) :
    groundRowPossible R S L π V p b B W n U H := by
  intro a x hap hax
  obtain ⟨G,hag,hg⟩ := exists_groundGeneric ho.preorder (ho.preorder.2.1 _ _ hap).1
  obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
  obtain ⟨v,hv,hy⟩ := h G hg (hg.upward hag hap) Q' Z' f a x hag hax
  obtain ⟨d,c,z,hdx,hdc,hcg,hnz,hdz⟩ := f.word_letter hw hn hv
  obtain ⟨e,_,hea,hec⟩ := hg.directed hag hcg
  exact ⟨d,c,z,(hl.2.1 _ _ hdx).1,hdx,hdc,⟨e,hea,hec⟩,hu _ _ hdz,
    (hg.embed_mem ho _ _).mp (hy _ hnz),hdz⟩

end Michael.Internal
