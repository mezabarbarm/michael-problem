module

public import Michael.Model.GroundTailFactorChart
public import Michael.Model.GroundQuotientFirstFailure

/-!
# Enumerating actual quotient orders in the extension

The clock J can be new. Only the book of old carriers, relations and
old restriction maps needs to be formed in the original model.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

private def quotientEntryF : Code 6 :=
  exQ (exQ (exQ (exQ (exQ (exQ
    (graphAtF 0 3 6 ⊓ (graphAtF 1 6 7 ⊓ (pairCodeF 7 8 9 ⊓ (pairCodeF 9 10 11 ⊓
      (allQ (iffQ (belongsF 12 4) (belongsF 12 8 ⊓
        exQ (graphAtF 11 12 13 ⊓ belongsF 13 2))) ⊓
      allQ (allQ (iffQ (graphAtF 5 12 13)
        (belongsF 12 4 ⊓ (belongsF 13 4 ⊓ graphAtF 10 12 13))))))))))))))

omit [M ⊨ ZFC.theory] in
private theorem realize_quotientEntry (v : Fin 6 → M) :
    quotientEntryF.Realize default v ↔
      ∃ i z S d L π, graphAt (v 0) (v 3) i ∧ graphAt (v 1) i z ∧ pairCode z S d ∧
        pairCode d L π ∧ groundQuotientView S L π (v 2) (v 4) (v 5) := by
  simp only [quotientEntryF,groundQuotientView,exQ,allQ,iffQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_pairCode]
  rfl

/-- Internal choice for a pair of witnesses, deliberately not requiring
uniqueness of the raw set coding an order relation. -/
private theorem choosePairs {W : M} (φ : Code 6) (v : Fin 3 → M)
    (h : ∀ n, belongs n W → ∃ x y, φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v n) x) y)) :
    ∃ A D, functionOn A W ∧ functionOn D W ∧
      ∀ n x y, graphAt A n x → graphAt D n y →
        φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v n) x) y) := by
  obtain ⟨A,hA,ha⟩ := ground_uniformize W (exQ φ) v (by
    intro n hn
    simp only [exQ,BoundedFormula.realize_ex]
    exact h n hn)
  simp only [exQ,BoundedFormula.realize_ex] at ha
  let ψ : Code 6 := exQ (graphAtF 3 4 6 ⊓ groundReindex φ ![0,1,2,4,6,5])
  have eq (n y : M) : ψ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v A) n) y) ↔
      ∃ x, graphAt A n x ∧ φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v n) x) y) := by
    simp only [ψ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_groundReindex]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg (φ.Realize (default : Empty → M))
    funext t
    fin_cases t <;> rfl
  obtain ⟨D,hD,hd⟩ := ground_uniformize W ψ (Fin.snoc v A) (by
    intro n hn
    obtain ⟨x,hx,_⟩ := hA.entry hn
    obtain ⟨y,hy⟩ := ha n x hx
    exact ⟨y,(eq n y).mpr ⟨x,hx,hy⟩⟩)
  refine ⟨A,D,hA,hD,?_⟩
  intro n x y hx hy
  obtain ⟨x',hx',hφ⟩ := (eq _ _).mp (hd n y hy)
  obtain rfl := hA.single hx hx'
  exact hφ

variable {P R t T C w W K κ I S L γ δ σ : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {J : hg.Extension ho.preorder}

theorem GroundGeneric.tail_orders
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hl : groundLayer T C w γ P R)
    (hγ : ordinalSet γ) (hδ : ordinalSet δ) (hδκ : isSubset δ κ)
    (hj : functionGraph J (hg.embed ho w) (hg.embed ho δ))
    (hbase : ∀ n i, graphAt J n i → isSubset (hg.embed ho γ) i) :
    ∃ A D, functionOn A (hg.embed ho w) ∧ functionOn D (hg.embed ho w) ∧
      ∀ n i Q Z, graphAt J n i → graphAt A n Q → graphAt D n Z →
        ∃ a S' L' π, i = hg.embed ho a ∧ groundLayer T C w a S' L' ∧
          groundHistoryProjection π S' P γ ∧ GroundFactor hg ho π S' L' Q Z := by
  let _ := hg.zfc ho
  obtain ⟨D₀,F,hD₀,hF,book⟩ := ground_tail_book hs ht hl hδ hδκ
  obtain ⟨H,hH⟩ := hg.generic_value ho
  have jon : functionOn J (hg.embed ho w) := ⟨_,hj⟩
  have cut (n i) (hi : graphAt J n i) : ∃ a, i = hg.embed ho a ∧ belongs a D₀ := by
    obtain ⟨a,ha,rfl⟩ := (hg.belongs_embed_iff ho i δ).mp (hj.value (jon.domain hi) hi)
    exact ⟨a,rfl,(hD₀ a).mpr ⟨hδ.1 _ ha,hδ.member ha,(hg.embed_subset ho _ _).mp (hbase n _ hi)⟩⟩
  have order (a S' L' π) (ha : belongs a D₀) (hs' : groundLayer T C w a S' L')
      (hp : groundHistoryProjection π S' P γ) : GroundProjection π S' L' P R ∧ preorderOn S' L' := by
    obtain ⟨had,hao,hga⟩ := (hD₀ a).mp ha
    have hak : isSubset a κ := fun x hx => hδκ x (had x hx)
    obtain ⟨S'',L'',c,hS',hL',_,ho'⟩ := ht.order hs.alphabet hak hao.1
    obtain ⟨rfl,rfl⟩ := hs'.unique ⟨hS',hL'⟩
    exact ⟨hp.projection hs.omega hs.alphabet ht hak hga hγ.1 hs'.1 hl.1 hs'.2 hl.2,ho'.preorder⟩
  obtain ⟨A,D,hA,hD,hr⟩ := choosePairs (W := hg.embed ho w) quotientEntryF ![J,hg.embed ho F,H] (by
    intro n hn
    obtain ⟨i,hi,_⟩ := jon.entry hn
    obtain ⟨a,rfl,ha⟩ := cut n i hi
    obtain ⟨z,hz,_⟩ := hF.entry ha
    obtain ⟨S',L',π,d,hs',hp,hd,hz'⟩ := (book a ha z).mp hz
    obtain ⟨hp',hl'⟩ := order a S' L' π ha hs' hp
    obtain ⟨Q,Z,k⟩ := hp'.factor hl' hg ho
    exact ⟨Q,Z,(realize_quotientEntry _).mpr ⟨_,_,_,_,_,_,hi,
      (hg.embed_graph ho F _ _).mpr hz,(hg.embed_pair ho _ _ _).mpr hz',
      (hg.embed_pair ho _ _ _).mpr hd,k.view hH⟩⟩)
  refine ⟨A,D,hA,hD,?_⟩
  intro n i Q Z hi hQ hZ
  obtain ⟨a,rfl,ha⟩ := cut n i hi
  obtain ⟨i',z,S',d,L',π,hi',hz,hz',hd,hv⟩ := (realize_quotientEntry _).mp (hr n Q Z hQ hZ)
  obtain rfl := jon.single hi hi'
  obtain ⟨a',z',hz₀,eq,rfl⟩ := (hg.graph_embed_iff ho F _ _).mp hz
  obtain rfl := hg.embed_injective ho eq
  obtain ⟨S₀,L₀,π₀,d₀,hs₀,hp₀,hd₀,hz'₀⟩ := (book _ ha _).mp hz₀
  obtain ⟨rfl,rfl⟩ := hz'.inj ((hg.embed_pair ho _ _ _).mpr hz'₀)
  obtain ⟨rfl,rfl⟩ := hd.inj ((hg.embed_pair ho _ _ _).mpr hd₀)
  obtain ⟨hp',hl'⟩ := order _ _ _ _ ha hs₀ hp₀
  exact ⟨_,_,_,_,rfl,hs₀,hp₀,GroundFactor.of_view hp' hl' hH hv⟩

end Michael.Internal
