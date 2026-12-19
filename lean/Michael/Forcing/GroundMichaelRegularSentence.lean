module

public import Michael.Forcing.GroundMichaelRegularPositive
public import Michael.Forcing.GroundRelativeConsistency

/-! # A first-order statement of the regular T1 Michael problem

The sentence asks only for regularity and closed points, not for a
clopen base.  The latter is used in the proof of the positive half.
All quantifiers, including the topology and the Baire factor, are internal.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ} {X T : M}

def groundClosedSingletonsF (X T : Fin n) : Code n :=
  let x := Fin.last n
  let V := Fin.last (n+1)
  let y := Fin.last (n+2)
  allQ <| impQ (belongsF x X.castSucc) <| exQ <|
    belongsF V T.castSucc.castSucc ⊓ (allQ <| iffQ (belongsF y V.castSucc)
      (belongsF y X.castSucc.castSucc.castSucc ⊓ notQ (sameF y x.castSucc.castSucc)))

theorem realize_groundClosedSingletons (X T : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundClosedSingletonsF X T).Realize a v ↔ groundClosedSingletons (v X) (v T) := by
  simp only [groundClosedSingletonsF,groundClosedSingletons,allQ,impQ,exQ,iffQ,notQ,Ne,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_iff,BoundedFormula.realize_not,
    realize_belongs,realize_same,Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularT1 (X T : M) : Prop :=
  groundClosedSingletons X T ∧
    ∀ U, belongs U T → ∀ x, belongs x U → ∃ V W,
      belongs V T ∧ belongs W T ∧ belongs x V ∧
        (∀ y, belongs y V → ¬belongs y W) ∧
        ∀ y, belongs y X → belongs y U ∨ belongs y W

def groundRegularT1F (X T : Fin n) : Code n :=
  let U := Fin.last n
  let x := Fin.last (n+1)
  let V := Fin.last (n+2)
  let W := Fin.last (n+3)
  let y := Fin.last (n+4)
  let t := T.castSucc.castSucc.castSucc.castSucc
  groundClosedSingletonsF X T ⊓ (allQ <| impQ (belongsF U T.castSucc) <|
    allQ <| impQ (belongsF x U.castSucc) <| exQ <| exQ <|
      belongsF V.castSucc t ⊓ (belongsF W t ⊓ (belongsF x.castSucc.castSucc V.castSucc ⊓
        ((allQ <| impQ (belongsF y V.castSucc.castSucc) (notQ (belongsF y W.castSucc))) ⊓
          (allQ <| impQ (belongsF y X.castSucc.castSucc.castSucc.castSucc.castSucc)
            (belongsF y U.castSucc.castSucc.castSucc.castSucc ⊔ belongsF y W.castSucc))))))

theorem realize_groundRegularT1 (X T : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularT1F X T).Realize a v ↔ groundRegularT1 (v X) (v T) := by
  simp only [groundRegularT1F,groundRegularT1,allQ,impQ,exQ,notQ,realize_groundClosedSingletons,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,BoundedFormula.realize_not,
    realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundClopenBase.regular (hc : groundClopenBase X T) (ht : groundClosedSingletons X T) :
    groundRegularT1 X T := by
  refine ⟨ht,?_⟩
  intro U hu x hx
  obtain ⟨V,W,hv,hw,hxv,hvu,he⟩ := hc U hu x hx
  refine ⟨V,W,hv,hw,hxv,fun y hy hyw => ((he y).mp hyw).2 hy,?_⟩
  intro y hy
  by_cases h : belongs y V
  · exact .inl (hvu y h)
  · exact .inr ((he y).mpr ⟨hy,h⟩)

def regularMichael (M : Type u) [language.Structure M] : Prop :=
  ∃ w B X T : M, omegaSet w ∧ baireSpace B w ∧ topology X T ∧ groundRegularT1 X T ∧
    lindelof X T w ∧ ¬productLindelof X T B w

def regularMichaelF : BooleanValued.SetTheory.Sentence :=
  exQ <| exQ <| exQ <| exQ <|
    omegaSetF 0 ⊓ (baireSpaceF 1 0 ⊓ (topologyF 2 3 ⊓ (groundRegularT1F 2 3 ⊓
      (lindelofF 2 3 0 ⊓ notQ (productLindelofF 2 3 1 0)))))

theorem realize_regularMichael (M : Type u) [language.Structure M] :
    (M ⊨ regularMichaelF) ↔ regularMichael M := by
  change (BoundedFormula.Realize regularMichaelF (default : Empty → M) (default : Fin 0 → M)) ↔ _
  simp only [regularMichaelF,regularMichael,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_not,realize_omegaSet,realize_baireSpace,
    realize_topology,realize_groundRegularT1,realize_lindelof,realize_productLindelof]
  rfl

theorem regularMichael_of_CH (hz : M ⊨ zfcCH) : regularMichael M := by
  obtain ⟨hzfc,hch⟩ := (model_zfcCH_iff M).mp hz
  let _ := hzfc
  obtain ⟨w,hw⟩ := ground_omega (M := M)
  obtain ⟨B,hB,_⟩ := ground_functions w w
  obtain ⟨X,T,ht,h1,hc,hl,hp⟩ := regular_michael_of_internal_CH hch hw hB
  exact ⟨w,B,X,T,hw,hB,ht,hc.regular h1,hl,hp⟩

theorem noMichael.not_regular [M ⊨ ZFC.theory] (hn : noMichael M) : ¬regularMichael M := by
  obtain ⟨w,B,hw,hB,hp⟩ := hn
  rintro ⟨w',B',X,T,hw',hB',ht,_,hl,hn⟩
  obtain rfl : w = w' := extensionality fun i => ⟨hw.2 w' hw'.1 i,hw'.2 w hw.1 i⟩
  obtain rfl : B = B' := extensionality fun g => (hB g).trans (hB' g).symm
  exact hn (hp X T ⟨ht,hl⟩)

theorem regularMichael_satisfiable_of_CH (hbase : zfcCH.IsSatisfiable) :
    (insert regularMichaelF ZFC.theory).IsSatisfiable := by
  classical
  let N := hbase.some
  have hz : N ⊨ zfcCH := inferInstance
  let : N ⊨ (insert regularMichaelF ZFC.theory) := ⟨fun φ hφ => by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact (realize_regularMichael N).mpr (regularMichael_of_CH hz)
    · exact ((model_zfcCH_iff N).mp hz).1.realize_of_mem _ hφ⟩
  exact Theory.Model.isSatisfiable N

theorem not_regularMichael_satisfiable_of_noMichael
    (hneg : (insert noMichaelF ZFC.theory).IsSatisfiable) :
    (insert regularMichaelF.not ZFC.theory).IsSatisfiable := by
  classical
  let N := hneg.some
  have hz : N ⊨ (insert noMichaelF ZFC.theory) := inferInstance
  let : N ⊨ ZFC.theory := ⟨fun φ hφ => hz.realize_of_mem _ (Set.mem_insert_of_mem _ hφ)⟩
  have hn := (realize_noMichael N).mp (hz.realize_of_mem _ (Set.mem_insert _ _))
  let : N ⊨ (insert regularMichaelF.not ZFC.theory) := ⟨fun φ hφ => by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact _root_.FirstOrder.Language.Sentence.realize_not N |>.mpr
        (fun h => hn.not_regular ((realize_regularMichael N).mp h))
    · exact hz.realize_of_mem _ (Set.mem_insert_of_mem _ hφ)⟩
  exact Theory.Model.isSatisfiable N

end Michael.Internal

