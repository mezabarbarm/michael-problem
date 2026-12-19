module

public import Michael.Ultra.GroundTreeCore
public import Michael.Forcing.GroundHistories

/-! # Simultaneous amalgamation of subtrees rooted at individual nodes -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L T s F : M} {d : ℕ}

def groundAncestors (T u A : M) : Prop :=
  ∀ v, belongs v A ↔ belongs v T ∧ isSubset v u

def groundTreeRespects (T F u : M) : Prop :=
  ∀ v V, belongs v T → isSubset v u → graphAt F v V → belongs u V

def groundTreeRespectsF (T F u : Fin d) : Code d :=
  let l (i : Fin d) := i.castSucc.castSucc
  let v := (Fin.last d).castSucc
  let V := Fin.last (d+1)
  allQ <| allQ <| impQ (belongsF v (l T)) <| impQ (isSubsetF v (l u)) <|
    impQ (graphAtF (l F) v V) (belongsF (l u) V)

omit [M ⊨ ZFC.theory] in
theorem realize_groundTreeRespects (T F u : Fin d) (a : Empty → M) (v : Fin d → M) :
    (groundTreeRespectsF T F u).Realize a v ↔ groundTreeRespects (v T) (v F) (v u) := by
  simp only [groundTreeRespectsF,groundTreeRespects,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_isSubset,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

private theorem prefix_domain_subset {i j f g B : M}
    (hf : functionGraph f i B) (hg : functionGraph g j B) (hfg : isSubset f g) :
    isSubset i j := by
  intro x hx
  obtain ⟨y,_,hxy,_⟩ := hf.2 x hx
  exact (show functionOn g j from ⟨B,hg⟩).domain (hxy.mono hfg)

private theorem same_length_prefix {i j f g u B : M}
    (hf : functionGraph f i B) (hg : functionGraph g i B) (hu : functionGraph u j B)
    (hfu : isSubset f u) (hgu : isSubset g u) : f = g :=
  (show groundRestriction f u i from ⟨⟨_,hf⟩,hfu⟩).unique ⟨_,hu⟩ ⟨⟨_,hg⟩,hgu⟩

theorem groundUltraTree.finite_ancestors (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) {u A : M} (hu : belongs u T) (hA : groundAncestors T u A) :
    groundFinite A w := by
  obtain ⟨i,hi,hui⟩ := (hT.2 u hu).2.1.1
  obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
  refine ⟨j,hj,ground_injection A j (functionGraphF 2 3 0) ![Ω,w]
    (fun v m => functionGraph v m Ω)
    (fun _ _ => realize_functionGraph _ _ _ _ _) ?_ ?_ ?_⟩
  · intro v hv
    obtain ⟨m,_,hm⟩ := (hT.2 v ((hA v).mp hv).1).2.1.1
    exact ⟨m,hm,fun _ q => q.domain_unique hm⟩
  · intro v hv m hm
    obtain ⟨m',hm',hvm'⟩ := (hT.2 v ((hA v).mp hv).1).2.1.1
    obtain rfl := hm.domain_unique hvm'
    exact (hij m).mpr (((hw.member_ordinal hm').subset_iff_le (hw.member_ordinal hi)).mp
      (prefix_domain_subset hm hui ((hA v).mp hv).2))
  · intro v hv z hz m hvz hzz
    exact same_length_prefix hvz hzz hui ((hA v).mp hv).2 ((hA z).mp hz).2

/-- If each old node has its own subtree with that same stem, all of the
subtrees can be respected at once. At a successor only the finitely
many requirements from its proper ancestors need to be met. -/
theorem groundUltraTree.fuse_ancestors (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hF : functionOn F T)
    (hFt : ∀ v V, graphAt F v V → groundUltraTree Ω w L U v V ∧ isSubset V T) :
    ∃ Q, groundUltraTree Ω w L U s Q ∧ isSubset Q T ∧
      ∀ u, belongs u Q → groundTreeRespects T F u := by
  obtain ⟨D,hD⟩ := ground_separate T (groundTreeRespectsF 0 1 2) ![T,F]
  have hd (u : M) : belongs u D ↔ belongs u T ∧ groundTreeRespects T F u := by
    rw [hD u,realize_groundTreeRespects]
    rfl
  have hsD : belongs s D := (hd s).mpr ⟨hT.1,fun v V hv hvs hvV => by
    have h := (extensionality fun x => ⟨hvs x,(hT.2 v hv).1 x⟩ : v = s)
    exact h ▸ (hFt v V hvV).1.1⟩
  have hsust : groundSustained Ω U D := by
    intro u huu
    obtain ⟨hut,hres⟩ := (hd u).mp huu
    obtain ⟨A,hA⟩ := ground_separate T (isSubsetF 1 0) ![u]
    have hAnc : groundAncestors T u A := by
      intro v
      rw [hA v,realize_isSubset]
      rfl
    let φ : Code 7 := exQ <| graphAtF 0 5 7 ⊓ belongsF 6 1 ⊓
      (allQ <| impQ (belongsF 8 6) <| exQ <|
        groundUltraNextF 2 3 8 9 ⊓ belongsF 9 7)
    have hφ (v E : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,U,Ω,u,T] v) E) ↔
      ∃ V, (graphAt F v V ∧ belongs E U) ∧
        ∀ e, belongs e E → ∃ x, groundUltraNext Ω u e x ∧ belongs x V := by
      simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
        BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_graphAt,
        realize_belongs,realize_groundUltraNext]
      rfl
    obtain ⟨J,hJ,hJs⟩ := ground_uniformize A φ ![F,U,Ω,u,T] (by
      intro v hv
      obtain ⟨hvt,hvu⟩ := (hAnc v).mp hv
      obtain ⟨V,hV,_⟩ := hF.entry hvt
      obtain ⟨E,hE,hEs⟩ := ((hFt v V hV).1.2 u (hres v V hvt hvu hV)).2.2.2
      exact ⟨E,(hφ _ _).mpr ⟨V,⟨hV,hE⟩,hEs⟩⟩)
    simp only [hφ] at hJs
    obtain ⟨C,hC,_⟩ := hJ.range
    obtain ⟨E,hE,hE'⟩ := hu.finite_intersection hw ((hT.finite_ancestors hw hut hAnc).image (hJ.onto hC))
      (fun Y hY => by
        obtain ⟨v,hv⟩ := (hC Y).mp hY
        obtain ⟨_,⟨_,h⟩,_⟩ := hJs v Y hv
        exact h)
    obtain ⟨B,hB,hB'⟩ := (hT.2 u hut).2.2.2
    obtain ⟨N,hN,hN'⟩ := hu.intersection E B hE hB
    refine ⟨N,hN,?_⟩
    intro e he
    obtain ⟨heE,heB⟩ := (hN' e).mp he
    obtain ⟨x,hx,hxt⟩ := hB' e heB
    refine ⟨x,hx,(hd x).mpr ⟨hxt,?_⟩⟩
    intro v V hv hvx hvV
    rcases hx.prefix_cases hw (hT.2 v hv).2.1.1 hvx with hvu|rfl
    · obtain ⟨Y,hY,_⟩ := hJ.entry ((hAnc v).mpr ⟨hv,hvu⟩)
      obtain ⟨V',⟨hV',_⟩,hV''⟩ := hJs v Y hY
      obtain rfl := hF.single hvV hV'
      obtain ⟨x',hx',hx'V⟩ := hV'' e (((hE' e).mp heE).2 Y ((hC Y).mpr ⟨v,hY⟩))
      obtain rfl := hx.unique hx'
      exact hx'V
    exact (hFt v V hvV).1.1
  obtain ⟨Q,hQ,hQD⟩ := hT.core hw (fun u hu => ((hd u).mp hu).1) hsust hsD
  exact ⟨Q,hQ,fun u hu => ((hd u).mp (hQD u hu)).1,fun u hu => ((hd u).mp (hQD u hu)).2⟩

end Michael.Internal
