module

public import Michael.Forcing.GroundBitValues

/-!
# From dense agreement of regular graphs to a power-set bound

Only the representatives are counted. Internal separation produces the
dense set used to choose a representative in a given generic extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t X V W A B p K Y : M}

def groundBitCover (P R X Y : M) : Prop :=
  ∀ V, groundBits P R X V → ∀ p, belongs p P → ∃ q, graphAt R q p ∧
    ∃ W, belongs W Y ∧ groundBits P R X W ∧ groundBitAgree R q V W

def groundBitCoverF (P R X Y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let V := (Fin.last n).castSucc.castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc
  let q := Fin.last (n+2)
  let W := Fin.last (n+3)
  allQ (impQ (groundBitsF P.castSucc R.castSucc X.castSucc (Fin.last n))
    (allQ (impQ (belongsF (Fin.last (n+1)) P.castSucc.castSucc)
      (exQ (graphAtF R.castSucc.castSucc.castSucc q p ⊓ exQ (belongsF W (l Y) ⊓
        (groundBitsF (l P) (l R) (l X) W ⊓ groundBitAgreeF (l R) q.castSucc V W)))))))

theorem realize_groundBitCover (P R X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBitCoverF P R X Y).Realize a v ↔ groundBitCover (v P) (v R) (v X) (v Y) := by
  simp only [groundBitCoverF,groundBitCover,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_groundBits,realize_groundBitAgree,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundBitCover.meet (h : groundBitCover P R X Y)
    {G : Set M} (hg : GroundGeneric P R G) (ho : preorderOn P R) (hv : groundBits P R X V) :
    ∃ q ∈ G, ∃ W, belongs W Y ∧ groundBits P R X W ∧ groundBitAgree R q V W := by
  obtain ⟨D,hD⟩ := ground_separate P (exQ (belongsF 6 3 ⊓
    (groundBitsF 0 1 2 6 ⊓ groundBitAgreeF 1 5 4 6))) ![P,R,X,Y,V]
  have hd (q : M) : belongs q D ↔ belongs q P ∧
      ∃ W, belongs W Y ∧ groundBits P R X W ∧ groundBitAgree R q V W := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundBits,realize_groundBitAgree]
    rfl
  have hden : groundDense P R D := by
    refine ⟨fun q hq => ((hd q).mp hq).1,fun p hp => ?_⟩
    obtain ⟨q,hq,hq'⟩ := h V hv p hp
    exact ⟨q,(hd q).mpr ⟨(ho.2.1 _ _ hq).1,hq'⟩,hq⟩
  obtain ⟨q,hq,hqd⟩ := hg.meet D hden
  exact ⟨q,hq,((hd q).mp hqd).2⟩

theorem groundBitCover.powerset (h : groundBitCover P R X Y)
    {G : Set M} (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hy : embeds Y K) {B : hg.Extension ho.preorder} (hb : powerSet B (hg.embed ho X)) :
    embeds B (hg.embed ho K) := by
  let _ := hg.zfc ho
  obtain ⟨H,hH⟩ := hg.generic_value ho
  obtain ⟨A,F,hF,he⟩ := ground_function (hg.embed ho Y)
    (groundReadBitsF 0 1 2 3) ![hg.embed ho X,H] (by
      intro V _
      simp only [realize_groundReadBits]
      exact ground_read_bits (hg.embed ho X) H V)
  simp only [realize_groundReadBits] at he
  apply embeds.trans _ (hg.embed_embeds ho hy)
  apply hF.reverse.of_subset
  intro x hx
  obtain ⟨V,hv,hr⟩ := hg.bits_of_subset ho ((hb x).mp hx)
  obtain ⟨p,hp,W,hw,hw',hag⟩ := h.meet hg ho.preorder hv
  have hr' := hg.bits_transfer ho hv hw' hp hag hH (hr H hH)
  have hwY := (hg.embed_mem ho W Y).mpr hw
  exact hF.1.value hwY ((he _ hwY x).mpr hr')

end Michael.Internal
