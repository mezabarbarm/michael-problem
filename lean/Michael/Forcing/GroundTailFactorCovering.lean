module

public import Michael.Forcing.GroundTailFactorData
public import Michael.Forcing.GroundMasterCoveringConverse
public import Michael.Forcing.GroundFactorCapture

/-! # Countable covering passes through the actual factor -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M N D : Type u} [language.Structure M] [language.Structure N] [language.Structure D]
variable [M ⊨ ZFC.theory] [N ⊨ ZFC.theory] [D ⊨ ZFC.theory]
variable {e : M → N} {a : M → D} {w X : M} {Y : N}

/-- A trace of a countable set of old objects is countable. Trace the
injection itself on a single old product, not just its domain. -/
theorem GroundTailTrace.countable (h : GroundTailTrace e a)
    (he : GroundTailCheck e w) (ha : GroundTailCheck a w)
    (hYw : embeds Y (e w)) :
    ∃ B, isSubset B (a X) ∧ embeds B (a w) ∧
      ∀ x, belongs x X → (belongs (e x) Y ↔ belongs (a x) B) := by
  obtain ⟨B,hBX,hB⟩ := h X Y
  obtain ⟨f,hf,hfi⟩ := hYw
  obtain ⟨V,hV,heq⟩ := h.graph he ha X w f
  have rel (x y : M) (hx : belongs x X) (hy : belongs y w) :
      graphAt V (a x) (a y) ↔ graphAt f (e x) (e y) :=
    (heq x hx y hy).symm
  have old (x y : D) (hxy : graphAt V x y) :
      ∃ s t, belongs s X ∧ belongs t w ∧ x = a s ∧ y = a t := by
    obtain ⟨r,hr,hp⟩ := hxy
    obtain ⟨u,hu,v,hv,hp'⟩ := hV r hr
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    obtain ⟨s,hs,rfl⟩ := (ha.members _ _).mp hu
    obtain ⟨t,ht,rfl⟩ := (ha.members _ _).mp hv
    exact ⟨s,t,hs,ht,rfl,rfl⟩
  have sub (x y : D) (hxy : graphAt V x y) :
      belongs x B ∧ belongs y (a w) := by
    obtain ⟨s,t,hs,ht,rfl,rfl⟩ := old x y hxy
    exact ⟨(hB _ hs).mp ((show functionOn f Y from ⟨e w,hf⟩).domain
      ((rel s t hs ht).mp hxy)),(ha.mem _ _).mpr ht⟩
  refine ⟨B,hBX,⟨V,⟨?_,?_⟩,?_⟩,hB⟩
  · intro r hr
    obtain ⟨u,_,v,_,hp⟩ := hV r hr
    have ⟨hxb,hyw⟩ := sub _ _ ⟨_,hr,hp⟩
    exact ⟨_,hxb,_,hyw,hp⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (ha.members u X).mp (hBX _ hu)
    obtain ⟨y,hy,hxy,_⟩ := hf.2 _ ((hB x hx).mpr hu)
    obtain ⟨z,hz,rfl⟩ := (he.members y w).mp hy
    refine ⟨_,(ha.mem _ _).mpr hz,(rel x z hx hz).mpr hxy,?_⟩
    intro v hv
    obtain ⟨x',z',hx',hz',ex,rfl⟩ := old _ _ hv
    obtain rfl := ha.inj ex
    exact congrArg a (he.inj ((show functionOn f Y from ⟨e w,hf⟩).single
      ((rel x z' hx hz').mp hv) hxy))
  · rintro u v z ⟨hu,hv⟩
    obtain ⟨i,j,hi,hj,rfl,rfl⟩ := old _ _ hu
    obtain ⟨i',j',hi',hj',rfl,ej⟩ := old _ _ hv
    obtain rfl := ha.inj ej
    exact congrArg a (he.inj (hfi _ _ _ ⟨(rel i j hi hj).mp hu,(rel i' j hi' hj).mp hv⟩))

variable [Countable M]
variable {P R b S L c π : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

/-- Tables depend on the order relation, not on any junk outside
ordered pairs in an arbitrary chosen relation code. -/
theorem GroundFactor.same_carrier_order
    (h : GroundFactor hg ho π S L Q Z)
    {Q' Z' : hg.Extension ho.preorder} (h' : GroundFactor hg ho π S L Q' Z') :
    Q = Q' ∧ ∀ u v, graphAt Z u v ↔ graphAt Z' u v := by
  let _ := hg.zfc ho
  have hQ : Q = Q' := extensionality (fun u => (h.carrier u).trans (h'.carrier u).symm)
  subst Q'
  exact ⟨rfl,fun u v => (h.rel u v).trans (h'.rel u v).symm⟩

theorem GroundFactor.laver_iff
    (h : GroundFactor hg ho π S L Q Z)
    {Q' Z' : hg.Extension ho.preorder} (h' : GroundFactor hg ho π S L Q' Z') :
    groundLaver Q Z (hg.embed ho w) ↔ groundLaver Q' Z' (hg.embed ho w) := by
  obtain ⟨rfl,hh⟩ := h.same_carrier_order h'
  simp only [groundLaver,groundDecisionTable,groundDecisionRow,groundFiniteRows,
    groundPossibilities,groundDecision,groundThinRows,groundCompatible,hh]

/-- This is supply for fixed countable families, not properness of an
arbitrary quotient. The full order covers countable sets in the final
extension, and traces transport the injection from the two-step model. -/
theorem GroundFactor.masters_of_full_covering
    (h : GroundFactor hg ho π S L Q Z)
    (hc : forcingOrder S L c)
    (honto : ∀ p, belongs p P → ∃ x, graphAt π x p)
    (hw : omegaSet w) (hm : groundMasterSupply S L w) :
    groundMasterSupply Q Z (hg.embed ho w) := by
  let _ := hg.zfc ho
  let _ : Countable (hg.Extension ho.preorder) :=
    (hg.interpret_surjective ho.preorder).countable
  have hq := h.forcing hc honto
  apply hq.masters_of_covering
  intro J hJ A hAQ hAw
  let _ := hJ.zfc hq
  obtain ⟨H,hH,hproj,himg⟩ := h.recover hJ
  let _ := hH.zfc hc
  let e := hJ.embed hq ∘ hg.embed ho
  have he := (hg.tail_check ho hw).comp (hJ.tail_check hq (hg.embed_omega ho hw))
  have ha := hH.tail_check hc hw
  have hAS : isSubset A (e S) := by
    intro u hu
    obtain ⟨q,hqQ,rfl⟩ := (hJ.belongs_embed_iff hq u Q).mp (hAQ u hu)
    obtain ⟨s,p,hsp,_,rfl⟩ := (h.carrier q).mp hqQ
    exact (he.mem s S).mpr ((show functionOn π S from ⟨P,h.projection.graph⟩).domain hsp)
  obtain ⟨B,hBS,hBw,hB⟩ := (h.trace hH hc hproj hJ himg hq).countable he ha hAw
  obtain ⟨U,_,hUw,hBU⟩ := hH.countable_ground_envelope hc hw hm hBS hBw
  refine ⟨hg.embed ho U,hg.embed_embeds ho hUw,?_⟩
  intro u hu
  obtain ⟨s,hs,rfl⟩ := (he.members u S).mp (hAS u hu)
  exact (he.mem s U).mpr ((ha.mem s U).mp (hBU _ ((hB s hs).mp hu)))

end Michael.Internal
