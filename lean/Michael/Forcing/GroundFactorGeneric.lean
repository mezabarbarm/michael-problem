module

public import Michael.Forcing.GroundFactor

/-!
# Factoring actual generic filters at an arbitrary prefix

A full generic over the original model whose projection is G gives a
quotient generic over M[G] and conversely.  In the forward direction
the dense set of the quotient may be new: a ground test is formed using
its *name*.  Neither external countability of M nor transitivity is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

namespace GroundFactor
variable (f : GroundFactor hg ho π S L Q Z)
include f

/-- The interpreted trace of every old dense set is dense in the quotient. -/
theorem trace_dense {D : M} (hD : groundDense S L D) :
    ∃ E, groundDense Q Z E ∧ ∀ u, belongs u E ↔ belongs u Q ∧ belongs u (hg.embed ho D) := by
  let _ := hg.zfc ho
  obtain ⟨E,hE⟩ := ground_separate Q (belongsF 1 0) ![hg.embed ho D]
  have he (u : hg.Extension ho.preorder) :
      belongs u E ↔ belongs u Q ∧ belongs u (hg.embed ho D) := by
    rw [hE,realize_belongs]
    rfl
  refine ⟨E,⟨fun _ h => ((he _).mp h).1,?_⟩,he⟩
  intro u hu
  obtain ⟨x,p,hxp,hp,rfl⟩ := (f.carrier _).mp hu
  obtain ⟨d,a,hdD,hdx,hda,ha⟩ :=
    f.projection.dense_in_fiber f.order ho.preorder hD hg hxp hp
  have hd := f.active.mpr ⟨a,ha,hda⟩
  exact ⟨_,(he _).mpr ⟨hd,(hg.embed_mem ho _ _).mpr hdD⟩,f.up hd hdx⟩

/-- No restriction to dense sets from the old model. -/
theorem meet_new (hH : GroundGeneric S L H) (hG : ∀ s ∈ H, ∀ p, graphAt π s p → p ∈ G)
    {D : hg.Extension ho.preorder} (hD : groundDense Q Z D) :
    ∃ s ∈ H, belongs (hg.embed ho s) D := by
  obtain ⟨Y,rfl⟩ := hg.interpret_surjective ho.preorder D
  let φ : Code 7 := exQ (graphAtF 0 6 7 ⊓ exQ (graphAtF 1 6 8 ⊓
    exQ (checkedNameF 2 4 7 9 ⊓ groundForceMemF 2 3 8 9 5)))
  obtain ⟨E,hE⟩ := ground_separate S φ ![L,π,P,R,b,Y.val]
  have he (q : M) : belongs q E ↔ belongs q S ∧ ∃ r, graphAt L q r ∧
      ∃ p, graphAt π q p ∧ ∃ x, checkedName P b r x ∧ groundForceMem P R p x Y.val := by
    simp only [hE,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_checkedName,realize_groundForceMem]
    rfl
  rcases hH.meet_or_avoid f.order E with ⟨q,hq,hqe⟩ | ⟨q,hq,havoid⟩
  · obtain ⟨_,r,hqr,p,hqp,x,hx,hforce⟩ := (he q).mp hqe
    rw [hx.unique (ho.checked r)] at hforce
    exact ⟨r,hH.upward hq hqr,(hg.interpret_mem ho.preorder (ho.check r) Y).mpr
      ⟨p,hG q hq p hqp,hforce⟩⟩
  · obtain ⟨a,_,hqa,_⟩ := f.projection.graph.2 q (hH.domain hq)
    obtain ⟨u,hu,huq⟩ := hD.2 _ (f.active.mpr ⟨a,hG q hq a hqa,hqa⟩)
    obtain ⟨r,p,hrp,hp,rfl⟩ := (f.carrier _).mp (hD.1 _ hu)
    obtain ⟨c,hc,hf⟩ := (hg.interpret_mem ho.preorder (ho.check r) Y).mp hu
    obtain ⟨k,_,hkp,hkc⟩ := hg.directed hp hc
    obtain ⟨t,htr,htk⟩ := f.projection.lift hrp hkp
    have htq := f.order.2.2 _ _ _ htr (f.down huq)
    exact (havoid t htq ((he t).mpr ⟨(f.order.2.1 _ _ htq).1,r,htr,k,htk,_,
      ho.checked r,hf.strengthen ho.preorder hkc⟩)).elim

theorem to_quotient (hH : GroundGeneric S L H)
    (hG : ∀ s ∈ H, ∀ p, graphAt π s p → p ∈ G) :
    GroundGeneric Q Z (hg.embed ho '' H) := by
  have act (s : M) (hs : s ∈ H) : belongs (hg.embed ho s) Q := by
    obtain ⟨p,_,hsp,_⟩ := f.projection.graph.2 s (hH.domain hs)
    exact f.active.mpr ⟨p,hG s hs p hsp,hsp⟩
  constructor
  · rintro _ ⟨s,hs,rfl⟩
    exact act s hs
  · exact hH.nonempty.image _
  · rintro _ v ⟨s,hs,rfl⟩ hsv
    obtain ⟨d,_,_,_,rfl⟩ := (f.carrier v).mp (f.preorder.2.1 _ _ hsv).2
    exact ⟨d,hH.upward hs (f.down hsv),rfl⟩
  · rintro _ _ ⟨s,hs,rfl⟩ ⟨d,hd,rfl⟩
    obtain ⟨r,hr,hrs,hrd⟩ := hH.directed hs hd
    exact ⟨_,⟨r,hr,rfl⟩,f.up (act r hr) hrs,f.up (act r hr) hrd⟩
  · intro D hD
    obtain ⟨s,hs,h⟩ := f.meet_new hH hG hD
    exact ⟨_,⟨s,hs,rfl⟩,h⟩

theorem of_quotient (hJ : GroundGeneric Q Z (hg.embed ho '' H)) :
    GroundGeneric S L H ∧ {p | ∃ s ∈ H, graphAt π s p} = G := by
  have inj := hg.embed_injective ho
  have act (s : M) (hs : s ∈ H) : belongs (hg.embed ho s) Q :=
    hJ.domain ⟨s,hs,rfl⟩
  have hH : GroundGeneric S L H := by
    constructor
    · intro s hs
      obtain ⟨p,_,hsp⟩ := f.active.mp (act s hs)
      exact (show functionOn π S from ⟨P,f.projection.graph⟩).domain hsp
    · obtain ⟨_,s,hs,_⟩ := hJ.nonempty
      exact ⟨s,hs⟩
    · intro s d hs hsd
      obtain ⟨r,hr,h⟩ := hJ.upward ⟨s,hs,rfl⟩ (f.up (act s hs) hsd)
      exact inj h ▸ hr
    · intro s d hs hd
      obtain ⟨_,⟨r,hr,rfl⟩,hrs,hrd⟩ :=
        hJ.directed (show hg.embed ho s ∈ hg.embed ho '' H from ⟨s,hs,rfl⟩)
          (show hg.embed ho d ∈ hg.embed ho '' H from ⟨d,hd,rfl⟩)
      exact ⟨r,hr,f.down hrs,f.down hrd⟩
    · intro D hD
      obtain ⟨E,hE,he⟩ := f.trace_dense hD
      obtain ⟨_,⟨x,hx,rfl⟩,he'⟩ := hJ.meet E hE
      exact ⟨x,hx,(hg.embed_mem ho _ _).mp ((he _).mp he').2⟩
  have sub : {p | ∃ s ∈ H, graphAt π s p} ⊆ G := by
    rintro p ⟨s,hs,hsp⟩
    obtain ⟨a,ha,hsa⟩ := f.active.mp (act s hs)
    exact (show functionOn π S from ⟨P,f.projection.graph⟩).single hsa hsp ▸ ha
  refine ⟨hH,Set.Subset.antisymm sub ?_⟩
  intro p hp
  have hK := hH.project f.order f.projection
  obtain ⟨D,hD⟩ := ground_separate P (graphAtF 0 2 1) ![R,p]
  have he (x : M) : belongs x D ↔ belongs x P ∧ graphAt R x p := by
    rw [hD,realize_graphAt]
    rfl
  rcases hK.meet_or_avoid ho.preorder D with ⟨x,hx,hxd⟩ | ⟨x,hx,hno⟩
  · exact hK.upward hx ((he _).mp hxd).2
  · obtain ⟨y,hy,hyx,hyp⟩ := hg.directed (sub hx) hp
    exact (hno y hyx ((he _).mpr ⟨hg.domain hy,hyp⟩)).elim

theorem generic_iff :
    GroundGeneric Q Z (hg.embed ho '' H) ↔
      GroundGeneric S L H ∧ {p | ∃ s ∈ H, graphAt π s p} = G := by
  refine ⟨f.of_quotient,?_⟩
  rintro ⟨hH,he⟩
  exact f.to_quotient hH (fun s hs p hsp => he ▸ (show p ∈ {p | ∃ s ∈ H, graphAt π s p}
    from ⟨s,hs,hsp⟩))

theorem recover {J : Set (hg.Extension ho.preorder)} (hJ : GroundGeneric Q Z J) :
    ∃ H, GroundGeneric S L H ∧ {p | ∃ s ∈ H, graphAt π s p} = G ∧ hg.embed ho '' H = J := by
  let H := hg.embed ho ⁻¹' J
  have he : hg.embed ho '' H = J := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    intro u hu
    obtain ⟨s,p,hsp,hp,rfl⟩ := (f.carrier u).mp (hJ.domain hu)
    exact ⟨s,hu,rfl⟩
  have hj : GroundGeneric Q Z (hg.embed ho '' H) := he.symm ▸ hJ
  exact ⟨H,(f.of_quotient hj).1,(f.of_quotient hj).2,he⟩

end GroundFactor
end Michael.Internal
