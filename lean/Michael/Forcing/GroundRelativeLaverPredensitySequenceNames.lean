module

public import Michael.Forcing.GroundRelativeLaverPredensitySequence

/-!
# A pair of prefix names valid for all generics

The first name reads pairs from the checked product S × Q; the second
names all the new lists, and is the one to feed into CS selection.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {τ σ c e d x X X₀ F₀ J₀ F J D a : M}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}

def groundWordSequenceNames (ho : forcingOrder P R c)
    (w L b B W σ Z τ J D d x m a A : M) (I v N Y : GroundName P) : Prop :=
  ∀ (G : Set M) (hg : GroundGeneric P R G),
    groundWordSequence (hg.embed ho w) (hg.embed ho L) (hg.embed ho b)
      (hg.embed ho B) (hg.embed ho W) (hg.embed ho σ) (hg.embed ho Z) (hg.embed ho τ)
      (hg.embed ho J) (hg.embed ho D) (hg.interpret ho.preorder I) (hg.embed ho d)
      (hg.embed ho x) (hg.interpret ho.preorder v) (hg.embed ho m) (hg.embed ho a)
      (hg.embed ho A) (hg.interpret ho.preorder N) (hg.interpret ho.preorder Y)

variable [Countable M]

theorem groundWordTables.sequence_names
    (old : groundWordTables ho π S L w b B W X₀ F₀ J₀)
    (family : groundWordTables hz σ S L w b B W X F J)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hc : ∀ x u a, graphAt σ x u → graphAt π x a → graphAt τ u a)
    (hl : preorderOn S L)
    (hlav : ∀ (G : Set M) (hg : GroundGeneric P R G) Q' Z',
      GroundFactor hg ho τ Q Z Q' Z' → groundLaver Q' Z' (hg.embed ho w))
    (hA : groundProduct A S Q) (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hD : groundDense S L D) (ha : graphAt π x a)
    {v : GroundName P} (hv : graphAt F₀ x v.val)
    {I : GroundName P}
    (hI : ∀ (G : Set M) (hg : GroundGeneric P R G) r,
      belongs (hg.embed ho r) (hg.interpret ho.preorder I) ↔ r ∈ G) :
    ∃ N Y : GroundName P, groundWordSequenceNames ho w L b B W σ Z τ J D d x m a A I v N Y := by
  have hxb := (old.dom x).mp (old.graph.domain hv)
  obtain ⟨z,hz'⟩ := pairCode_exists x e
  have hzA := (hA z).mpr ⟨x,(hl.2.1 _ _ hxb).1,e,hz.2.2.2.1,hz'⟩
  let r : Fin 17 → GroundName P := ![ho.check w,ho.check L,ho.check b,ho.check B,ho.check W,
    ho.check σ,ho.check Z,ho.check τ,ho.check J,ho.check D,I,ho.check d,ho.check x,v,
    ho.check m,ho.check a,ho.check A]
  obtain ⟨N,hN⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1
    (exQ groundWordSequenceF) r (by
      intro G hg _
      let _ := hg.zfc ho
      simp only [exQ,BoundedFormula.realize_ex,realize_groundWordSequence]
      change ∃ N Y, groundWordSequence (hg.embed ho w) (hg.embed ho L) (hg.embed ho b)
        (hg.embed ho B) (hg.embed ho W) (hg.embed ho σ) (hg.embed ho Z) (hg.embed ho τ)
        (hg.embed ho J) (hg.embed ho D) (hg.interpret ho.preorder I) (hg.embed ho d)
        (hg.embed ho x) (hg.interpret ho.preorder v) (hg.embed ho m) (hg.embed ho a)
        (hg.embed ho A) N Y
      apply ground_word_sequence ⟨_,(hg.embed_mem ho z A).mpr hzA⟩
      intro hag k hk
      obtain ⟨k,hk₀,rfl⟩ := (hg.belongs_embed_iff ho k w).mp hk
      obtain ⟨l,hlw,hkl,_⟩ := hm.1.2 _ hk₀
      obtain ⟨S',L',f⟩ := hπ.factor hl hg ho
      obtain ⟨Q',Z',g⟩ := hτ.factor hz.preorder hg ho
      have hword := old.read x a ha v hv G hg ((hI _ hg _).mp hag) _ _ f
      obtain ⟨s,t,C,hcand⟩ := family.candidate f g hσ hc (hlav _ hg _ _ g) hd hD hxb hlw hword
        (K := I) (hI _ hg)
      obtain ⟨z',hp⟩ := pairCode_exists s t
      refine ⟨_,s,t,C,(hg.embed_graph ho m k l).mpr hkl,⟨z',?_,hp⟩,hcand⟩
      have hs := (hg.embed_subset ho D S).mpr hD.1 s hcand.1
      obtain ⟨u,_,htu⟩ := hcand.2.2.2.1
      obtain ⟨t',u',ht',heq,_⟩ := (hg.graph_embed_iff ho Z t u).mp htu
      have ht : belongs t (hg.embed ho Q) := heq.symm ▸
        (hg.embed_mem ho t' Q).mpr (hz.2.1 _ _ ht').1
      exact ((hg.embed_product ho hA) _).mpr ⟨s,hs,t,ht,hp⟩)
  obtain ⟨Y,hY⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1
    groundWordSequenceF (Fin.snoc r N) (by
      intro G hg _
      rw [Fin.comp_snoc]
      exact BoundedFormula.realize_ex.mp (hN G hg (hg.top_mem ho)))
  refine ⟨N,Y,?_⟩
  intro G hg
  let _ := hg.zfc ho
  have h := hY G hg (hg.top_mem ho)
  rw [Fin.comp_snoc,realize_groundWordSequence] at h
  exact h

theorem groundWordSequenceNames.pair_function {I v N Y : GroundName P}
    (h : groundWordSequenceNames ho w L b B W σ Z τ J D d x m a A I v N Y) :
    ho.forcesFunction c N w A := by
  let r : Fin 3 → GroundName P := ![N,ho.check w,ho.check A]
  have hr : Subtype.val ∘ r = ![N.val,(ho.check w).val,(ho.check A).val] := by
    funext i; fin_cases i <;> rfl
  unfold forcingOrder.forcesFunction
  rw [← hr]
  apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ r).mpr
  intro G hg _
  exact (realize_functionGraph _ _ _ _ _).mpr (h _ hg).1

end Michael.Internal
