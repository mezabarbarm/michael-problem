module

public import Michael.Forcing.GroundTailFactorMix
public import Michael.Forcing.GroundRelativeLaverPredensityOrder
public import Michael.Forcing.GroundRelativeLaverPredensityCompose
public import Michael.Forcing.GroundThread

/-!
# Pulling a new thread back to a single old relation

A coherent thread on the quotient Si/G need not be an old set.
Nevertheless, below one member of G, forcing its entries over the
base gives an old relation on Si. It is constant already on compatible
*ground* conditions, and is dense in the original thread on active
conditions. A countable envelope can be taken in the old model before
performing any mixing.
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

variable {D B w : M} {V H₀ σ : hg.Extension ho.preorder}

/-- A partial relation constant on compatible arguments. -/
structure GroundLabelRelation (S L D F : M) : Prop where
  entry : ∀ a s, graphAt F a s → belongs a S ∧ belongs s D
  persistent : ∀ a s a', graphAt F a s → graphAt L a' a → graphAt F a' s
  agree : ∀ a s a' s', graphAt F a s → graphAt F a' s' → groundCompatible L a a' → s = s'

variable [Countable M]

/-- A condition of the base forces consistency for the named quotient
order, not just for the ground order or individual pairs. -/
theorem GroundFactor.thread_cone (k : GroundFactor hg ho π S L Q Z)
    (hv : groundThread Q Z σ H₀ V) :
    ∃ (N : GroundName P), hg.interpret ho.preorder N = V ∧
      ∃ c ∈ G, ∀ (H : Set M) (hh : GroundGeneric P R H), c ∈ H →
        ∀ Q' Z', GroundFactor hh ho π S L Q' Z' →
          ∀ a s a' s', graphAt (hh.interpret ho.preorder N) a s →
            graphAt (hh.interpret ho.preorder N) a' s' → groundCompatible Z' a a' → s = s' := by
  let _ := hg.zfc ho
  obtain ⟨N,hN⟩ := hg.interpret_surjective ho.preorder V
  obtain ⟨M₀,hm⟩ := k.projection.order_name k.order ho
  let φ : Code 2 := allQ (allQ (allQ (allQ (impQ (graphAtF 0 2 3)
    (impQ (graphAtF 0 4 5) (impQ (groundCompatibleF 1 2 4) (sameF 3 5)))))))
  let u : Fin 2 → GroundName P := ![N,M₀]
  have eq {H : Set M} (hh : GroundGeneric P R H) {Q' Z'} (k' : GroundFactor hh ho π S L Q' Z') :
      φ.Realize default (hh.interpret ho.preorder ∘ u) ↔
        ∀ a s a' s', graphAt (hh.interpret ho.preorder N) a s →
          graphAt (hh.interpret ho.preorder N) a' s' → groundCompatible Z' a a' → s = s' := by
    simp only [φ,u,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_graphAt,realize_groundCompatible,realize_same,groundCompatible]
    change (∀ a s a' s', graphAt (hh.interpret ho.preorder N) a s →
      graphAt (hh.interpret ho.preorder N) a' s' →
      (∃ z, graphAt (hh.interpret ho.preorder M₀) z a ∧ graphAt (hh.interpret ho.preorder M₀) z a') →
      s = s') ↔ _
    simp only [hm _ hh _ _ k']
  have hc := hv.2.2.2.1
  rw [←hN] at hc
  obtain ⟨c,hc,hf⟩ := (hg.truth ho.preorder φ u).mp ((eq hg k).mpr hc)
  exact ⟨N,hN,c,hc,fun _ hh hc' _ _ k' =>
    (eq hh k').mp ((hh.truth ho.preorder φ u).mpr ⟨c,hc',hf⟩)⟩

theorem GroundFactor.expose_thread (k : GroundFactor hg ho π S L Q Z)
    (hv : groundThread Q Z σ H₀ V) (hD : isSubset H₀ (hg.embed ho D)) :
    ∃ F, GroundLabelRelation S L D F ∧
      (∀ a s, belongs (hg.embed ho a) Q → graphAt F a s →
        graphAt V (hg.embed ho a) (hg.embed ho s)) ∧
      ∀ a s, graphAt V (hg.embed ho a) (hg.embed ho s) →
        ∃ a', belongs (hg.embed ho a') Q ∧ graphAt L a' a ∧ graphAt F a' s := by
  let _ := hg.zfc ho
  obtain ⟨N,hN,c,hc,hname⟩ := k.thread_cone hv
  obtain ⟨B,hB⟩ := ground_union₂ S D
  obtain ⟨W,hW⟩ := ho.decision_values N B
  obtain ⟨F,hF⟩ := groundLocalRequest.relation S D
    (exQ (exQ (exQ (graphAtF 0 5 7 ⊓ (graphAtF 1 7 2 ⊓ (graphAtF 1 7 8 ⊓
      (graphAtF 3 5 9 ⊓ atomLookupF 4 8 9 6))))))) ![π,R,c,L,W]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_atomLookup] at hF
  change ∀ a s, graphAt F a s ↔ belongs a S ∧ belongs s D ∧
    ∃ d p u, graphAt π a d ∧ graphAt R d c ∧ graphAt R d p ∧ graphAt L a u ∧ atomLookup W p u s at hF
  have entry (a s : M) (h : graphAt F a s) : belongs a S ∧ belongs s D :=
    ⟨((hF _ _).mp h).1,((hF _ _).mp h).2.1⟩
  have persist (a s a' : M) (h : graphAt F a s) (ha : graphAt L a' a) : graphAt F a' s := by
    obtain ⟨_,hs,d,p,u,hd,hdc,hdp,hau,hval⟩ := (hF a s).mp h
    have ha' := (k.order.2.1 _ _ ha).1
    obtain ⟨d',_,hd',_⟩ := k.projection.graph.2 _ ha'
    have hdd := k.projection.mono hd' hd ha
    exact (hF _ _).mpr ⟨ha',hs,d',p,u,hd',ho.2.2.1 _ _ _ hdd hdc,
      ho.2.2.1 _ _ _ hdd hdp,k.order.2.2 _ _ _ ha hau,hval⟩
  have read {H : Set M} (hh : GroundGeneric P R H) {Q' Z'}
      (k' : GroundFactor hh ho π S L Q' Z') (a s : M) (ha : belongs (hh.embed ho a) Q')
      (h : graphAt F a s) :
      c ∈ H ∧ ∃ u, graphAt Z' (hh.embed ho a) (hh.embed ho u) ∧
        graphAt (hh.interpret ho.preorder N) (hh.embed ho u) (hh.embed ho s) := by
    obtain ⟨_,hs,d,p,u,hd,hdc,hdp,hau,hval⟩ := (hF a s).mp h
    obtain ⟨d',hd',hd''⟩ := k'.active.mp ha
    obtain rfl := (show functionOn π S from ⟨P,k.projection.graph⟩).single hd hd''
    have hp := hh.upward hd' hdp
    exact ⟨hh.upward hd' hdc,u,k'.up ha hau,(hh.value_iff ho N u s).mpr
      ⟨p,hp,(hW p (hh.domain hp) u ((hB _).mpr (.inl (k.order.2.1 _ _ hau).2))
        s ((hB _).mpr (.inr hs))).mp hval⟩⟩
  refine ⟨F,⟨entry,persist,?_⟩,?_,?_⟩
  · rintro a s a' s' h h' ⟨l,hla,hla'⟩
    obtain ⟨d,hd,hld,_⟩ := k.projection.graph.2 l (k.order.2.1 _ _ hla).1
    obtain ⟨H,hdH,hh⟩ := exists_groundGeneric ho.preorder hd
    obtain ⟨Q',Z',k'⟩ := k.projection.factor k.order hh ho
    have hl := k'.active.mpr ⟨d,hdH,hld⟩
    obtain ⟨hc',u,hlu,hu⟩ := read hh k' l s hl (persist a s l h hla)
    obtain ⟨_,u',hlu',hu'⟩ := read hh k' l s' hl (persist a' s' l h' hla')
    exact hh.embed_injective ho (hname H hh hc' _ _ k' _ _ _ _ hu hu' ⟨_,hlu,hlu'⟩)
  · intro a s ha h
    obtain ⟨_,u,hau,hu⟩ := read hg k a s ha h
    rw [hN] at hu
    exact hv.2.2.1 _ _ _ hu hau
  · intro a s h
    obtain ⟨ha,hs⟩ := hv.entry h
    obtain ⟨d,hd,had⟩ := k.active.mp ha
    have hsD := (hg.embed_mem ho _ _).mp (hD _ hs)
    rw [←hN] at h
    obtain ⟨p,hp,hval⟩ := (hg.value_iff ho N a s).mp h
    obtain ⟨v,hv,hvc,hvp⟩ := hg.directed hc hp
    obtain ⟨l,hl,hlv,hld⟩ := hg.directed hv hd
    obtain ⟨a',haa,ha'⟩ := k.projection.lift had hld
    obtain ⟨ha'S,haS⟩ := k.order.2.1 _ _ haa
    exact ⟨a',k.active.mpr ⟨l,hl,ha'⟩,haa,(hF _ _).mpr
      ⟨ha'S,hsD,l,p,a,ha',ho.2.2.1 _ _ _ hlv hvc,ho.2.2.1 _ _ _ hlv hvp,haa,
        (hW p (hg.domain hp) a ((hB _).mpr (.inl haS)) s ((hB _).mpr (.inr hsD))).mpr hval⟩⟩

/-- The whole new range lies in a single countable ground set. -/
theorem GroundFactor.expose_small_thread (k : GroundFactor hg ho π S L Q Z)
    (hv : groundThread Q Z σ H₀ V) (hH₀ : isSubset H₀ (hg.embed ho B))
    (hw : omegaSet w) (hm : groundMasterSupply P R w) (hsmall : embeds H₀ (hg.embed ho w)) :
    ∃ D F, isSubset D B ∧ embeds D w ∧ GroundLabelRelation S L D F ∧
      (∀ a s, belongs (hg.embed ho a) Q → graphAt F a s →
        graphAt V (hg.embed ho a) (hg.embed ho s)) ∧
      ∀ a s, graphAt V (hg.embed ho a) (hg.embed ho s) →
        ∃ a', belongs (hg.embed ho a') Q ∧ graphAt L a' a ∧ graphAt F a' s := by
  obtain ⟨D,hD,hDw,hsub⟩ := hg.countable_ground_envelope ho hw hm hH₀ hsmall
  obtain ⟨F,hF,hread,hdrive⟩ := k.expose_thread hv hsub
  exact ⟨D,F,hD,hDw,hF,hread,hdrive⟩

end Michael.Internal
