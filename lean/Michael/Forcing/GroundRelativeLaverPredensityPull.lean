module

public import Michael.Forcing.GroundRelativeLaverPredensityHulls

/-! # Pulling a new tagged request back to the old order

A tag from the quotient is remembered as an upper bound, not
identified with the condition whose restriction decides its name.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}

theorem groundFactorHull.old_request (h : groundFactorHull hg ho T E B Y U)
    (f : GroundFactor hg ho π S L Q Z) (k : GroundFactor hg ho σ T K B Y)
    (j : GroundTailFactor hg ho τ B Y Q Z ρ)
    (hp : belongs (hg.embed ho p) Q) (hf : groundLocalRequest Z B ρ U (hg.embed ho p) X) :
    ∃ F a, a ∈ G ∧
      (∀ q d, graphAt π q d → graphAt R d a → graphAt L q p → groundLocalRequest L T τ E q F) ∧
      ∀ r x, belongs (hg.embed ho r) Q → graphAt F r x →
        ∃ s, graphAt Z (hg.embed ho r) (hg.embed ho s) ∧ graphAt X (hg.embed ho s) (hg.embed ho x) := by
  obtain ⟨N,hN⟩ := hg.interpret_surjective ho.preorder X
  let φ : Code 10 := belongsF 9 0 ⊓ (exQ (graphAtF 1 9 10 ⊓ graphAtF 2 8 10) ⊓
    exQ (graphAtF 2 8 10 ⊓ exQ (graphAtF 3 8 11 ⊓
      exQ (checkedNameF 4 6 10 12 ⊓ exQ (checkedNameF 4 6 9 13 ⊓ groundForcedGraphF 4 5 11 7 12 13)))))
  obtain ⟨F,hF⟩ := groundLocalRequest.relation S T φ ![E,τ,L,π,P,R,b,N.val]
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_checkedName,realize_groundForcedGraph] at hF
  change ∀ r x, graphAt F r x ↔ belongs r S ∧ belongs x T ∧ belongs x E ∧
    (∃ u, graphAt τ x u ∧ graphAt L r u) ∧ ∃ s, graphAt L r s ∧ ∃ d, graphAt π r d ∧
      ∃ m, checkedName P b s m ∧ ∃ n, checkedName P b x n ∧ groundForcedGraph P R d N.val m n at hF
  obtain ⟨C,hC⟩ := ground_separate S (exQ (graphAtF 0 3 2 ⊓ exQ (graphAtF 1 3 4))) ![L,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hC
  change ∀ u, belongs u C ↔ belongs u S ∧ ∃ r, graphAt L r u ∧ ∃ x, graphAt F r x at hC
  obtain ⟨a,ha,hcone⟩ := f.localize (D := C) hp (by
    intro u hup
    obtain ⟨s,x,hsu,hsx⟩ := hf.2 _ hup
    obtain ⟨hxu,hx,v,hxv,hsv⟩ := hf.1 s x hsx
    obtain ⟨x,_,hx',_,rfl⟩ := (k.carrier _).mp hx
    obtain ⟨s,c,hsc,hc,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hsu).1
    obtain ⟨v,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hsv).2
    have hxt := (show functionOn σ T from ⟨P,k.projection.graph⟩).domain hx'
    have hxv' := (hg.embed_graph ho _ _ _).mp ((j.read _ _).mp hxv).2
    rw [← hN] at hsx
    obtain ⟨d,hd,hval⟩ := (hg.value_iff ho N s x).mp hsx
    obtain ⟨e,_,hec,hed⟩ := hg.directed hc hd
    obtain ⟨r,hrs,hre⟩ := f.projection.lift hsc hec
    refine (hC u).mpr ⟨(f.order.2.1 _ _ (f.down hup)).1,r,
      f.order.2.2 _ _ _ hrs (f.down hsu),x,(hF _ _).mpr
      ⟨(f.order.2.1 _ _ hrs).1,hxt,(h.points x hxt).mpr hxu,
       ⟨v,hxv',f.order.2.2 _ _ _ hrs (f.down hsv)⟩,s,hrs,e,hre,_,
        ho.checked s,_,ho.checked x,?_⟩⟩
    exact groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![N.val,(ho.check s).val,(ho.check x).val]) hval ho.preorder hed)
  refine ⟨F,a,ha,?_,?_⟩
  · intro q d hqd hda hqp
    constructor
    · intro r x hrx
      obtain ⟨_,hxt,hxe,hv,_⟩ := (hF _ _).mp hrx
      exact ⟨hxe,hxt,hv⟩
    · intro u huq
      obtain ⟨c,_,huc,_⟩ := f.projection.graph.2 u (f.order.2.1 _ _ huq).1
      obtain ⟨_,r,hru,x,hrx⟩ := (hC _).mp (hcone u c huc
        (ho.2.2.1 _ _ _ (f.projection.mono huc hqd huq) hda) (f.order.2.2 _ _ _ huq hqp))
      exact ⟨r,x,hru,hrx⟩
  · intro r x hr hrx
    obtain ⟨_,_,_,_,s,hrs,d,hrd,m,hm,n,hn,hval⟩ := (hF _ _).mp hrx
    obtain ⟨c,hc,hrc⟩ := f.active.mp hr
    obtain rfl := (show functionOn π S from ⟨P,f.projection.graph⟩).single hrc hrd
    rw [hm.unique (ho.checked s),hn.unique (ho.checked x)] at hval
    refine ⟨s,f.up hr hrs,?_⟩
    rw [← hN]
    exact (hg.value_iff ho N s x).mpr ⟨_,hc,hval⟩

end Michael.Internal
