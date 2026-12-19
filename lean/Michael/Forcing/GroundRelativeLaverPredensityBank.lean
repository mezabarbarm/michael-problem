module

public import Michael.Forcing.GroundRelativeLaverPredensitySequenceForce

/-!
# An internal family of choices for a pair of cuts

The same function T works for every old x below b.  The first-order
predicate does not quantify externally over generics or use countability.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

set_option maxHeartbeats 1200000

def groundWordBankAt (P R c w L b B W σ Z τ J D d m π F₀ A I x z : M) : Prop :=
  ∃ v a N Y, graphAt F₀ x v ∧ graphAt π x a ∧ pairCode z N Y ∧
    groundName P N ∧ groundName P Y ∧
      groundWordSequenceForce P R c w L b B W σ Z τ J D I d x v m a A N Y

def groundWordBankAtF {n : ℕ} (P R c w L b B W σ Z τ J D d m π F₀ A I x z : Fin n) : Code n :=
  groundReindex (exQ (exQ (exQ (exQ (graphAtF 16 19 21 ⊓ (graphAtF 15 19 22 ⊓
    (pairCodeF 20 23 24 ⊓ (groundNameF 0 23 ⊓ (groundNameF 0 24 ⊓
    groundWordSequenceForceF 0 1 2 3 4 5 6 7 8 9 10 11 12 18 13 19 21 14 22 17 23 24)))))))))
    ![P,R,c,w,L,b,B,W,σ,Z,τ,J,D,d,m,π,F₀,A,I,x,z]

theorem realize_groundWordBankAt {n : ℕ} (P R c w L b B W σ Z τ J D d m π F₀ A I x z : Fin n)
    (u : Empty → M) (r : Fin n → M) :
    (groundWordBankAtF P R c w L b B W σ Z τ J D d m π F₀ A I x z).Realize u r ↔
    groundWordBankAt (r P) (r R) (r c) (r w) (r L) (r b) (r B) (r W) (r σ) (r Z)
      (r τ) (r J) (r D) (r d) (r m) (r π) (r F₀) (r A) (r I) (r x) (r z) := by
  simp only [groundWordBankAtF,groundWordBankAt,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_pairCode,realize_groundName,realize_groundWordSequenceForce]
  rfl

def groundWordBank (P R c w L b B W σ Z τ J D d m π X₀ F₀ A T : M) : Prop :=
  functionOn T X₀ ∧ ∃ I, groundName P I ∧
    (∀ z s, graphAt I z s ↔ belongs s P ∧ checkedName P c s z) ∧
    ∀ x z, graphAt T x z → groundWordBankAt P R c w L b B W σ Z τ J D d m π F₀ A I x z

def groundWordBankF {n : ℕ} (P R c w L b B W σ Z τ J D d m π X₀ F₀ A T : Fin n) : Code n :=
  groundReindex (functionOnF 19 16 ⊓ exQ (groundNameF 0 20 ⊓
    (allQ (allQ (iffQ (graphAtF 20 21 22) (belongsF 22 0 ⊓ checkedNameF 0 2 22 21))) ⊓
      allQ (allQ (impQ (graphAtF 19 21 22)
        (groundWordBankAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 17 18 20 21 22))))))
    ![P,R,c,w,L,b,B,W,σ,Z,τ,J,D,d,m,π,X₀,F₀,A,T]

theorem realize_groundWordBank {n : ℕ} (P R c w L b B W σ Z τ J D d m π X₀ F₀ A T : Fin n)
    (u : Empty → M) (r : Fin n → M) :
    (groundWordBankF P R c w L b B W σ Z τ J D d m π X₀ F₀ A T).Realize u r ↔
    groundWordBank (r P) (r R) (r c) (r w) (r L) (r b) (r B) (r W) (r σ) (r Z) (r τ)
      (r J) (r D) (r d) (r m) (r π) (r X₀) (r F₀) (r A) (r T) := by
  simp only [groundWordBankF,groundWordBank,realize_groundReindex,exQ,allQ,impQ,iffQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_iff,realize_functionOn,realize_groundName,
    realize_graphAt,realize_belongs,realize_checkedName,realize_groundWordBankAt]
  rfl

variable {τ σ c e d x X X₀ F₀ J₀ F J D a T : M}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}

theorem GroundName.canonical_filter {I : GroundName P}
    (hi : ∀ z s, graphAt I.val z s ↔ belongs s P ∧ checkedName P c s z)
    (ho : forcingOrder P R c) (G : Set M) (hg : GroundGeneric P R G) (a : M) :
    belongs (hg.embed ho a) (hg.interpret ho.preorder I) ↔ a ∈ G := by
  rw [hg.belongs_iff_entry ho.preorder]
  constructor
  · rintro ⟨p,hp,z,hz,e⟩
    obtain rfl := (hg.checked_eq ho (ho.checked a) (((hi _ _).mp hz).2)).mp e
    exact hp
  · intro ha
    exact ⟨a,ha,_,(hi _ _).mpr ⟨hg.domain ha,ho.checked a⟩,rfl⟩

variable [Countable M]

theorem groundWordTables.bank
    (old : groundWordTables ho π S L w b B W X₀ F₀ J₀)
    (family : groundWordTables hz σ S L w b B W X F J)
    (hπ : GroundProjection π S L P R) (hσ : GroundProjection σ S L Q Z)
    (hτ : GroundProjection τ Q Z P R)
    (hc : ∀ x u a, graphAt σ x u → graphAt π x a → graphAt τ u a)
    (hl : preorderOn S L)
    (hlav : ∀ (G : Set M) (hg : GroundGeneric P R G) Q' Z',
      GroundFactor hg ho τ Q Z Q' Z' → groundLaver Q' Z' (hg.embed ho w))
    (hA : groundProduct A S Q) (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hD : groundDense S L D) :
    ∃ T, groundWordBank P R c w L b B W σ Z τ J D d m π X₀ F₀ A T := by
  obtain ⟨i,hi,hif⟩ := ho.generic_name
  let I : GroundName P := ⟨i,hi⟩
  let u : Fin 19 → M := ![P,R,c,w,L,b,B,W,σ,Z,τ,J,D,d,m,π,F₀,A,i]
  let φ : Code 21 := groundWordBankAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20
  have eq (x z : M) : φ.Realize default (Fin.snoc (Fin.snoc u x) z) ↔
      groundWordBankAt P R c w L b B W σ Z τ J D d m π F₀ A i x z :=
    realize_groundWordBankAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨T,hT,hT'⟩ := ground_uniformize X₀ φ u (by
    intro x hx
    obtain ⟨v,hxv,_⟩ := old.graph.entry hx
    obtain ⟨a,_,hxa,_⟩ := hπ.graph.2 _ (hl.2.1 _ _ ((old.dom x).mp hx)).1
    let V : GroundName P := ⟨v,old.name x v hxv⟩
    obtain ⟨N,Y,h⟩ := old.sequence_names family hπ hσ hτ hc hl hlav hA hd hm hD hxa
      (v := V) hxv (I := I) (GroundName.canonical_filter (I := I) hif ho)
    obtain ⟨z,hz⟩ := pairCode_exists N.val Y.val
    exact ⟨z,(eq x z).mpr ⟨v,a,N.val,Y.val,hxv,hxa,hz,N.property,Y.property,
      (groundWordSequenceNames.force_iff (ho := ho) (I := I) (v := V) (N := N) (Y := Y)).mpr h⟩⟩)
  exact ⟨T,hT,i,hi,hif,fun x z h => (eq x z).mp (hT' x z h)⟩

end Michael.Internal
