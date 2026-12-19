module

public import Michael.Forcing.GroundRelativeLaverPredensityIntervals
public import Michael.Forcing.GroundRelativeLaverGuards

/-!
# Meeting old dense sets along a new (possibly non-hull) reading

For a single value x of the reading, use the closed thread for {x}.
Its next request and then its closed thread are available in U. This
is done separately for each x, so it requires neither the old reading
nor the new relation of guards to be in U.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {T C κ K γ i j k τ σ V D x a : M}

structure groundLocalMasterSystem (T C w κ K U : M) : Prop extends
    groundMasterSystem T C w κ K U where
  adjacent : ∀ i, belongs i κ → belongs i U → groundLocalAdjacent T C w i U
  restrictions : ∀ i j, ordinalSet i → isSubset i κ → belongs i U → ∀ x y,
    groundHistory x j C w → belongs x U → groundRestriction y x i → belongs y U
  singletons : ∀ j, ordinalSet j → isSubset j κ → ∀ x, groundHistory x j C w → belongs x U →
    ∃ X, belongs X U ∧ singletonSet X x

theorem groundThreadClosed.below_hull
    (h : groundThreadClosed P R S L π U) (ho : preorderOn P R)
    (hl : preorderOn S L) (hπ : GroundProjection π S L P R)
    (hm : groundMasterOn P R U p) (hap : graphAt R a p)
    (hD : groundDense S L D) (hd : belongs D U)
    (hx : belongs x S) (hX : ∃ X, belongs X U ∧ singletonSet X x)
    (hax : ∃ c, graphAt π x c ∧ graphAt R a c) :
    ∃ y, belongs y D ∧ belongs y U ∧ graphAt L y x ∧
      ∃ c, graphAt π y c ∧ groundCompatible R a c := by
  obtain ⟨X,hxu,hx'⟩ := hX
  have hxs : isSubset X S := fun y hy => ((hx' y).mp hy).symm ▸ hx
  obtain ⟨F,_,ht⟩ := (h X hxu hxs).2
  obtain ⟨Y,hyu,hn⟩ := ht.2.2 D hd hD
  have hys : isSubset Y S := fun y hy => hD.1 _ ((hn y).mp hy).1
  obtain ⟨G,_,hg⟩ := (h Y hyu hys).2
  have hpre : groundProjectedPredense R π X a := by
    obtain ⟨c,hxc,hac⟩ := hax
    intro d hda
    exact ⟨x,(hx' x).mpr rfl,c,hxc,d,ho.1 _ (ho.2.1 _ _ hda).1,ho.2.2 _ _ _ hda hac⟩
  have hpred := hn.predense ho hπ hl ht.1 hD hpre
  obtain ⟨b,y,hba,hby⟩ := hg.1.decides hpred (ho.1 _ (ho.2.1 _ _ hap).1)
  have hy := hg.2.1 p hm b y (ho.2.2 _ _ _ hba hap) hby
  obtain ⟨hyD,e,u,d,heu,hyu',hyd,hde⟩ := (hn y).mp (hg.1.entry hby).2
  obtain rfl := (hx' u).mp (ht.1.entry heu).2
  obtain ⟨c,hyc,hbc⟩ := hg.1.2.1 b y hby
  exact ⟨y,hyD,hy,hyu',c,hyc,b,hba,hbc⟩

namespace groundLocalMasterSystem
variable (hm : groundLocalMasterSystem T C w κ K U)
include hm

theorem closed_at (hj : ordinalSet j) (hjκ : isSubset j κ) (hS : groundLayer T C w γ S L)
    (hσ : groundHistoryProjection σ S Q j) (hju : belongs j U)
    (hxu : belongs x U) {y : M} (hxy : graphAt σ x y) : belongs y U := by
  have hxS := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hxy
  exact hm.restrictions j γ hj hjκ hju _ _ ((hS.1 _).mp hxS) hxu (hσ.2 _ _ hxy)

/-- The next cut may be arbitrarily far above i, as long as the smaller
interval assertion is available. The test D need not be open. -/
theorem step_dense (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U)
    (hS : groundLayer T C w γ S L)
    (hi : belongs i γ) (hiu : belongs i U) (hj : belongs j γ) (hju : belongs j U)
    (hij : isSubset i j) (hs : groundLaverLocalStage T C w U S L i p V)
    (had : groundLocalInterval T C w U i j)
    (hd : belongs D U) (hD : groundDense S L D) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (∀ a y, graphAt V' a y → belongs y D) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨P,R,π,W,hP,hπ,hp,hmp,hW,hpre,ht,hval⟩ := hs.witness
  have hoi := hγ.member hi
  have hoj := hγ.member hj
  have hiκ : isSubset i κ := fun x hx => hγκ _ (hγ.1 i hi x hx)
  have hjκ : isSubset j κ := fun x hx => hγκ _ (hγ.1 j hj x hx)
  obtain ⟨Q,Z,hQ⟩ := hm.layer hoj hjκ
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hS.1 hQ.1 (hγ.1 j hj)
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hQ.1 hP.1 hij
  have ho := hm.order hoi hiκ hP
  have hz := hm.order hoj hjκ hQ
  have hl := hm.order hγ hγκ hS
  have hpj := hm.restrict hoi hjκ hij hP hQ hτ
  have hpr := hm.restrict hoi hγκ (hγ.1 i hi) hP hS hπ
  have hc := hm.closed i γ hoi hγ hγκ hiu hγu (hγ.1 i hi) P R hP S L hS π hπ
  obtain ⟨J,hJ⟩ := groundLocalRequest.relation D Q (belongsF 2 0 ⊓ graphAtF 1 2 3) ![U,σ]
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at hJ
  change ∀ y t, graphAt J y t ↔ belongs y D ∧ belongs t Q ∧ belongs y U ∧ graphAt σ y t at hJ
  have hg : groundLaverGuards S σ Z U J := by
    intro y t hyt
    obtain ⟨hy,ht',hyu,he⟩ := (hJ y t).mp hyt
    exact ⟨hD.1 _ hy,hyu,hm.closed_at hoj hjκ hS hσ hju hyu he,t,he,hz.1 t ht'⟩
  have hposs : groundGuardPossible R L V p J τ := by
    intro a x hap hax
    have hx := hW _ (ht.entry hax).2
    have hsing := hm.singletons γ hγ hγκ x ((hS.1 x).mp hx) (hval a x hap hax)
    obtain ⟨y,hyd,hyu,hyx,c,hyc,hac⟩ := hc.below_hull ho hl hpr hmp hap hD hd hx hsing
      (ht.2.1 _ _ hax)
    have hy := hD.1 _ hyd
    obtain ⟨t,ht',hyt,_⟩ := hσ.1.2 y hy
    obtain ⟨d,_,htd,_⟩ := hτ.1.2 t ht'
    obtain rfl := hπ.1.single hy hyc (hπ.compose_at hS.1 hσ hτ hyt htd)
    exact ⟨y,t,c,(hJ y t).mpr ⟨hyd,ht',hyu,hyt⟩,hyx,htd,hac⟩
  obtain ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',hrange,hcone⟩ :=
    hposs.transport hg ho hz hpj (had _ _ hP _ _ hQ _ hτ) hp hmp ht hpre
  have hqQ := (show functionOn τ Q from ⟨P,hτ.1⟩).domain hqp
  refine ⟨q,V',⟨Q,Z,σ,Y,hQ,hσ,hqQ,hq,hys,hpre',ht',
      fun _ _ _ e => hyu _ (ht'.entry e).2⟩,hτ.2 _ _ hqp,?_,?_⟩
  · intro a y hay
    obtain ⟨t,hyt⟩ := hrange y (ht'.entry hay).2
    exact ((hJ y t).mp hyt).1
  · intro I A hA hv hv'
    apply groundLaverLocalStage.limit_link hS hQ hτ hqQ hA hv hv'
    intro d y a hdq hdy hda
    exact (hcone d y a hdq hdy hda).2

end groundLocalMasterSystem
end Michael.Internal
