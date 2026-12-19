module

public import Michael.Forcing.GroundPrefixContinuum

/-!
# Transport of regular-valued graphs along prefix projections

Inverse images preserve regularity. The direct image of a graph of
regular sets is used in the other direction when the sets are constant
on fibres. Both constructions are internal.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q S F w V W A B p a C T β b : M}

def groundGraphPreimage (P F A B : M) : Prop :=
  ∀ p, belongs p B ↔ belongs p P ∧ ∃ a, graphAt F p a ∧ belongs a A

def groundGraphPreimageF (P F A B : Fin n) : Code n :=
  let p := Fin.last n
  let a := Fin.last (n+1)
  allQ (iffQ (belongsF p B.castSucc) (belongsF p P.castSucc ⊓
    exQ (graphAtF F.castSucc.castSucc p.castSucc a ⊓ belongsF a A.castSucc.castSucc)))

theorem realize_groundGraphPreimage (P F A B : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundGraphPreimageF P F A B).Realize e v ↔ groundGraphPreimage (v P) (v F) (v A) (v B) := by
  simp only [groundGraphPreimageF,groundGraphPreimage,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

/-- V is on the full order, W on its projection. -/
def groundBitTransport (F V W : M) : Prop :=
  ∀ i A B, graphAt V i A → graphAt W i B → ∀ p a, graphAt F p a → (belongs p A ↔ belongs a B)

def groundBitTransportF (F V W : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let A := (Fin.last (n+1)).castSucc
  let B := Fin.last (n+2)
  let p := (Fin.last (n+3)).castSucc
  let a := Fin.last (n+4)
  allQ (allQ (allQ (impQ (graphAtF (l V) i A) (impQ (graphAtF (l W) i B)
    (allQ (allQ (impQ (graphAtF (l F).castSucc.castSucc p a)
      (iffQ (belongsF p A.castSucc.castSucc) (belongsF a B.castSucc.castSucc)))))))))

theorem realize_groundBitTransport (F V W : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitTransportF F V W).Realize e v ↔ groundBitTransport (v F) (v V) (v W) := by
  simp only [groundBitTransportF,groundBitTransport,allQ,impQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_iff,
    realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem ground_graph_preimage (P F A : M) : ∃! B, groundGraphPreimage P F A B := by
  obtain ⟨B,hB⟩ := ground_separate P (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![F,A]
  have hb : groundGraphPreimage P F A B := by
    intro p
    simp only [hB,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    rfl
  exact ⟨B,hb,fun _ h => extensionality fun p => (h p).trans (hb p).symm⟩

theorem groundGraphPreimage.read (h : groundGraphPreimage P F A B)
    (hf : functionGraph F P Q) (hp : graphAt F p a) : belongs p B ↔ belongs a A := by
  have hpP := (show functionOn F P from ⟨Q,hf⟩).domain hp
  refine (h p).trans ⟨?_,fun ha => ⟨hpP,a,hp,ha⟩⟩
  rintro ⟨_,c,hc,hca⟩
  exact (hf.single hpP hc hp) ▸ hca

theorem groundGraphPreimage.regular (h : groundGraphPreimage P F A B)
    (ho : preorderOn P R) (hf : GroundProjection F P R Q S)
    (ha : groundRegular Q S A) : groundRegular P R B := by
  have sub : isSubset B P := fun p hp => ((h p).mp hp).1
  have low : groundLower P R B := by
    refine ⟨sub,fun p q hqp hp => ?_⟩
    obtain ⟨_,a,hpa,haa⟩ := (h p).mp hp
    obtain ⟨b,_,hqb,_⟩ := hf.graph.2 q (ho.2.1 _ _ hqp).1
    exact (h.read hf.graph hqb).mpr (ha.1.2 _ _ (hf.mono hqb hpa hqp) haa)
  refine ⟨low,fun p => ⟨fun hp => ⟨sub p hp,fun q hqp =>
    ⟨q,ho.1 _ (ho.2.1 _ _ hqp).1,low.2 _ _ hqp hp⟩⟩,?_⟩⟩
  rintro ⟨hp,hd⟩
  obtain ⟨a,haQ,hpa,_⟩ := hf.graph.2 p hp
  apply (h.read hf.graph hpa).mpr
  apply (ha.2 a).mpr
  refine ⟨haQ,fun b hba => ?_⟩
  obtain ⟨q,hqp,hqb⟩ := hf.lift hpa hba
  obtain ⟨r,hrq,hr⟩ := hd q hqp
  obtain ⟨_,c,hrc,hc⟩ := (h r).mp hr
  exact ⟨c,hf.mono hrc hqb hrq,hc⟩

theorem GroundProjection.lift_bits (hf : GroundProjection F P R Q S) (ho : preorderOn P R)
    (hw : groundBits Q S w W) :
    ∃ V, groundBits P R w V ∧ groundBitTransport F V W := by
  let φ : Code 5 := exQ (graphAtF 0 3 5 ⊓ groundGraphPreimageF 1 2 5 4)
  have eq (i A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![W,P,F] i) A) ↔
      ∃ B, graphAt W i B ∧ groundGraphPreimage P F B A := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundGraphPreimage]
    rfl
  obtain ⟨D,V,hV,he⟩ := ground_function w φ ![W,P,F] (by
    intro i hi
    simp only [eq]
    obtain ⟨B,hB,_⟩ := hw.1.entry hi
    obtain ⟨A,hA,hu⟩ := ground_graph_preimage P F B
    refine ⟨A,⟨B,hB,hA⟩,?_⟩
    rintro A' ⟨B',hB',hA'⟩
    obtain rfl := hw.1.single hB hB'
    exact hu _ hA')
  simp only [eq] at he
  have hv : functionOn V w := ⟨D,hV.1⟩
  refine ⟨V,⟨hv,?_⟩,?_⟩
  · intro i A hA
    obtain ⟨B,hB,hpre⟩ := (he i (hv.domain hA) A).mp hA
    exact hpre.regular ho hf (hw.2 i B hB)
  · intro i A B hA hB p a hp
    obtain ⟨B',hB',hpre⟩ := (he i (hv.domain hA) A).mp hA
    obtain rfl := hw.1.single hB hB'
    exact hpre.read hf.graph hp

theorem groundPrefixStage.project_bits (hf : groundPrefixStage P R T C w β Q S b F)
    (ho : preorderOn P R) (hv : groundBits P R w V)
    (hd : ∀ i A, graphAt V i A → groundDepends F A) :
    ∃ W, groundBits Q S w W ∧ groundBitTransport F V W := by
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ groundGraphImageF 1 4 3)
  have eq (i B : M) : φ.Realize default (Fin.snoc (Fin.snoc ![V,F] i) B) ↔
      ∃ A, graphAt V i A ∧ groundGraphImage F A B := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundGraphImage]
    rfl
  obtain ⟨D,W,hW,he⟩ := ground_function w φ ![V,F] (by
    intro i hi
    simp only [eq]
    obtain ⟨A,hA,_⟩ := hv.1.entry hi
    obtain ⟨B,hB,hu⟩ := ground_graph_image hf.proj.graph (hv.2 _ _ hA).1.1
    refine ⟨B,⟨A,hA,hB⟩,?_⟩
    rintro B' ⟨A',hA',hB'⟩
    obtain rfl := hv.1.single hA hA'
    exact hu _ hB')
  simp only [eq] at he
  have hw : functionOn W w := ⟨D,hW.1⟩
  refine ⟨W,⟨hw,?_⟩,?_⟩
  · intro i B hB
    obtain ⟨A,hA,himg⟩ := (he i (hw.domain hB) B).mp hB
    exact hf.regular_image ho (hv.2 _ _ hA) (hd i A hA) himg
  · intro i A B hA hB p a hp
    obtain ⟨A',hA',himg⟩ := (he i (hw.domain hB) B).mp hB
    obtain rfl := hv.1.single hA hA'
    exact (hd i A hA).read himg hp

theorem groundBitTransport.agree {V' W' : M}
    (h : groundBitTransport F V W) (h' : groundBitTransport F V' W')
    (hf : GroundProjection F P R Q S) (ho : preorderOn P R)
    (hv : groundBits P R w V) (hw : groundBits Q S w W) (hw' : groundBits Q S w W')
    (hp : graphAt F p a) (he : groundBitAgree S a W W') : groundBitAgree R p V V' := by
  intro i A A' hi hi' r hr
  obtain ⟨c,_,hrc,_⟩ := hf.graph.2 r (ho.2.1 _ _ hr).1
  obtain ⟨B,hB,_⟩ := hw.1.entry (hv.1.domain hi)
  obtain ⟨B',hB',_⟩ := hw'.1.entry (hv.1.domain hi)
  exact (h i A B hi hB r c hrc).trans ((he i B B' hB hB' c (hf.mono hrc hp hr)).trans
    (h' i A' B' hi' hB' r c hrc).symm)

end Michael.Internal
