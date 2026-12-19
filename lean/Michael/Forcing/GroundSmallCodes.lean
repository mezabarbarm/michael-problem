module

public import Michael.Forcing.GroundSequenceSize
public import Michael.Forcing.GroundIndexSystem

/-!
# Internal codes of countable diagrams under CH

Images under injections give injections between the internal powersets.
Function graphs on two internally countable sets can thus be coded in
the powerset of the ground's ω, and in its ω₁ under CH.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundGraphImage (f X Y : M) : Prop :=
  ∀ y, belongs y Y ↔ ∃ x, belongs x X ∧ graphAt f x y

def groundGraphImageF (f X Y : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Y.castSucc)
    (exQ (belongsF (Fin.last (n+1)) X.castSucc.castSucc ⊓
      graphAtF f.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundGraphImage (f X Y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundGraphImageF f X Y).Realize e v ↔ groundGraphImage (v f) (v X) (v Y) := by
  simp only [groundGraphImageF,groundGraphImage,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {A B P Q f X X' Y w W K κ I C : M}

theorem ground_graph_image (hf : functionGraph f A B) (hX : isSubset X A) :
    ∃! Y, groundGraphImage f X Y := by
  obtain ⟨Y,hY⟩ := ground_separate B (exQ (belongsF 3 1 ⊓ graphAtF 0 3 2)) ![f,X]
  have hy : groundGraphImage f X Y := by
    intro y
    simp only [hY,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,hxy⟩ := h
    exact hf.value (hX x hx) hxy
  exact ⟨Y,hy,fun Z hz => extensionality fun y => (hz y).trans (hy y).symm⟩

theorem groundGraphImage.subset (h : groundGraphImage f X Y)
    (hf : functionGraph f A B) (hX : isSubset X A) : isSubset Y B := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (h y).mp hy
  exact hf.value (hX x hx) hxy

theorem groundGraphImage.injective (h : groundGraphImage f X Y)
    (h' : groundGraphImage f X' Y) (hf : injectiveGraph f A B)
    (hX : isSubset X A) (hX' : isSubset X' A) : X = X' := by
  have sub {D E : M} (hd : isSubset D A) (hD : groundGraphImage f D Y)
      (hE : groundGraphImage f E Y) : isSubset D E := by
    intro x hx
    obtain ⟨y,_,hxy,_⟩ := hf.1.2 x (hd x hx)
    obtain ⟨x',hx',hx'y⟩ := (hE y).mp ((hD y).mpr ⟨x,hx,hxy⟩)
    exact (hf.2 x' x y ⟨hx'y,hxy⟩) ▸ hx'
  exact extensionality fun x => ⟨sub hX h h' x,sub hX' h' h x⟩

theorem embeds.powersets (h : embeds A B) (hP : powerSet P A) (hQ : powerSet Q B) :
    embeds P Q := by
  obtain ⟨f,hf⟩ := h
  refine ground_injection P Q (groundGraphImageF 0 1 2) ![f] (groundGraphImage f)
    (fun _ _ => realize_groundGraphImage _ _ _ _ _)
    (fun X hx => ground_graph_image hf.1 ((hP X).mp hx))
    (fun X hx Y hy => (hQ Y).mpr (hy.subset hf.1 ((hP X).mp hx))) ?_
  intro X hx X' hx' Y hy hy'
  exact hy.injective hy' hf ((hP X).mp hx) ((hP X').mp hx')

theorem groundFunctions.powerset (hX : groundFunctions X A B)
    (hW : groundProduct W A B) (hP : powerSet P W) : embeds X P := by
  apply embeds.subset
  intro f hf
  apply (hP f).mpr
  intro p hp
  obtain ⟨a,ha,b,hb,hpair⟩ := ((hX f).mp hf).1 p hp
  exact (hW p).mpr ⟨a,ha,b,hb,hpair⟩

theorem groundFunctions.countable_code (hX : groundFunctions X A B)
    (hw : omegaSet w) (ha : embeds A w) (hb : embeds B w) (hP : powerSet P w) :
    embeds X P := by
  obtain ⟨D,hD,_⟩ := ground_product A B
  obtain ⟨E,hE,_⟩ := ground_product w w
  obtain ⟨Q,hQ⟩ := ground_powerset D
  have hDw := (hD.embeds hE ha hb).trans
    (embeds_pairs_omega hw (fun p hp => (hE p).mp hp))
  exact (hX.powerset hD hQ).trans (hDw.powersets hQ hP)

theorem groundIndexSystem.powersets_small (h : groundIndexSystem w P K κ I C)
    (ha : embeds A w) (hQ : powerSet Q A) : embeds Q K :=
  (ha.powersets hQ h.powers).trans h.intoFirst

theorem groundIndexSystem.functions_small (h : groundIndexSystem w P K κ I C)
    (ha : embeds A w) (hb : embeds B w) (hX : groundFunctions X A B) : embeds X K :=
  (hX.countable_code h.omega ha hb h.powers).trans h.intoFirst

theorem groundIndexSystem.sequence_subsets_small (h : groundIndexSystem w P K κ I C)
    (ha : embeds A w) {T : M} (hT : groundSequences T A w) (hQ : powerSet Q T) :
    embeds Q K :=
  h.powersets_small (hT.countable h.omega ha) hQ

end Michael.Internal
