module

public import Michael.Model.GroundSumLocalInvariant
public import Michael.Forcing.GroundRelativeLaverPredensityTransition

/-!
# From local choices in quotient extensions to the limit bound

No sequence of masters, readings, good states, transition relations
or compatible choices of witnesses across generics is assumed. The
first step, from a safe reading at the empty cut to J(0), already
handles the zeroth row. Subsequent steps from J(n) to J(n+1) handle
row n+1. The cuts themselves and the table families are internal.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w U γ S L J H F f b B W E d n m i j p q v v' D Y Y' K κ : M}

/-- The block hypothesis does not mention reading relations. The required
pick may depend on the individual name and on the previous generic. -/
def groundLaverBlock (T C w U S L b B W E H d i j m Y Y' : M) : Prop :=
  ∀ P R π, groundLayer T C w i P R → groundHistoryProjection π S P i →
  ∃ Q Z σ τ c e A A' N N' D, ∃ ho : forcingOrder P R c, ∃ hz : forcingOrder Q Z e,
    groundLayer T C w j Q Z ∧ groundHistoryProjection σ S Q j ∧
    groundHistoryProjection τ Q P i ∧ groundLocalAdvance P R Q Z τ U ∧
    groundWordTables ho π S L w b B W A N Y ∧
    groundWordTables hz σ S L w b B W A' N' Y' ∧ isSubset D S ∧
    ∀ I : GroundName P, (∀ (G : Set M) (hg : GroundGeneric P R G) a,
      belongs (hg.embed ho a) (hg.interpret ho.preorder I) ↔ a ∈ G) →
      ∀ p, belongs p P → groundMasterOn P R U p →
      ∀ x, belongs x U → graphAt L x b → ∀ M' : GroundName P, graphAt N x M'.val →
      ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      (∃ a ∈ G, graphAt π x a) →
      groundWordPicked hg ho w L b B W σ Z τ Y' D U d x m E H I (hg.interpret ho.preorder M')

variable [Countable M]

theorem groundLaverBlock.next
    (block : groundLaverBlock T C w U S L b B W E H d i j m Y Y')
    (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L) (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ n A, graphAt E n A → groundPossibilities L b B W n A)
    (hij : belongs i j) (hjγ : belongs j γ) (hmw : belongs m w)
    (hj : graphAt J m j) (hD : graphAt H m D) (hY' : graphAt F j Y')
    (hold : groundLaverSafe T C w U S B H Y i p v) :
    ∃ q v', groundLaverGood T C w U S L b B W J H F m q v' ∧ isSubset p q ∧
      ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨P,R,π,X,hP,hπ,hp,hpm,hX,hpre,htv,hfit⟩ := hold
  obtain ⟨Q,Z,σ,τ,c,e,A,A',N,N',D',ho,hz,hQ,hσ,hτ,hadv,old,family,hsub,pick⟩ :=
    block P R π hP hπ
  have hiγ := hγ.1 j hjγ i hij
  have hπ' := hπ.projection hm.omega hm.alphabet hm.rules hγκ (hγ.1 i hiγ)
    (hγ.member hiγ).1 hS.1 hP.1 hS.2 hP.2
  have hσ' := hσ.projection hm.omega hm.alphabet hm.rules hγκ (hγ.1 j hjγ)
    (hγ.member hjγ).1 hS.1 hQ.1 hS.2 hQ.2
  have hτ' := hτ.projection hm.omega hm.alphabet hm.rules (hm.ordinal.1 j (hγκ j hjγ))
    ((hγ.member hjγ).1 i hij) (hγ.member hiγ).1 hQ.1 hP.1 hQ.2 hP.2
  obtain ⟨I,hI⟩ := ho.filter_name
  obtain ⟨q,v',hs,hr,hread,hfit',hlink⟩ :=
    old.advance family hm.omega hl ht hE he hS hQ hπ' hσ' hτ' hσ hτ hadv hp hpm htv hpre
      (fun a x ha hx => (hfit a x ha hx).1) (fun a x ha hx => (hfit a x ha hx).2)
      hmw hD hsub hI (pick I hI p hp hpm)
  obtain ⟨Q',Z',π',X',hQ',hπ'',hq,hm',hX',hd',ht',hu'⟩ := hs.witness
  obtain ⟨rfl,rfl⟩ := hQ.unique hQ'
  exact ⟨q,v',⟨j,D,Y',hj,hD,hY',⟨Q,Z,π',X',hQ,hπ'',hq,hm',hX',hd',ht',
    fun a x ha hx => ⟨hu' a x ha hx,hfit' a x ha hx⟩⟩,hread⟩,hr.2,hlink⟩

/-- Reduction to quotient picks and one safe initialization. In particular
the initial reading need not already decide even the zeroth letter. -/
theorem groundLaverBlock.capture
    (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L) (hb : belongs b S)
    (ht : groundDecisionTable L b w B W)
    (hE : functionOn E w) (he : ∀ n A, graphAt E n A → groundPossibilities L b B W n A)
    (hj : functionGraph J w γ)
    (hpos : ∀ e j, isEmptySet e → graphAt J e j → belongs e j)
    (hinc : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j)
    (hco : ∀ k, belongs k γ → ∃ n i, graphAt J n i ∧ belongs k i)
    (hs : groundSlalom w f H) (hF : functionOn F γ)
    (hstart : ∃ e p v Y, isEmptySet e ∧ graphAt F e Y ∧ groundLaverSafe T C w U S B H Y e p v)
    (blocks : ∀ m i j Y Y', belongs m w → graphAt J m j →
      (isEmptySet m ∧ i = m ∨ ∃ n, isSuccessor n m ∧ graphAt J n i) →
      graphAt F i Y → graphAt F j Y' → groundLaverBlock T C w U S L b B W E H d i j m Y Y') :
    ∃ q, graphAt L q b ∧ groundThinRows L q w B W f := by
  have hon : functionOn J w := ⟨γ,hj⟩
  have start : ∃ e p v, isEmptySet e ∧ groundLaverGood T C w U S L b B W J H F e p v := by
    obtain ⟨e,p,v,Y,he₀,hY,hold⟩ := hstart
    obtain ⟨e',hew,hee⟩ := hm.omega.1.1
    obtain rfl := he₀.unique hee
    obtain ⟨j,hj',_⟩ := hon.entry hew
    have hjγ := hj.value hew hj'
    obtain ⟨Y',hY',_⟩ := hF.entry hjγ
    obtain ⟨D,hD,_⟩ := hs.1.entry hew
    obtain ⟨q,v',hgood,_⟩ := (blocks e e j Y Y' hew hj' (.inl ⟨he₀,rfl⟩) hY hY').next
      hm hγ hγκ hS hl ht hE he (hpos e j he₀ hj') hjγ hew hj' hD hY' hold
    exact ⟨e,q,v',he₀,hgood⟩
  obtain ⟨I,G,A,hchain,hrows⟩ := groundLaverGood.assemble hm hγ hγκ hS hj hinc hco hs start (by
    rintro n m i j p v _ hnm hi hj' ⟨i',_,Y,hi',_,hY,hold,_⟩
    obtain rfl := hon.single hi hi'
    have hmw := hon.domain hj'
    have hjγ := hj.value hmw hj'
    obtain ⟨Y',hY',_⟩ := hF.entry hjγ
    obtain ⟨D,hD,_⟩ := hs.1.entry hmw
    exact (blocks m i j Y Y' hmw hj' (.inr ⟨n,hnm,hi⟩) hY hY').next
      hm hγ hγκ hS hl ht hE he (hinc n m i j hnm hi hj') hjγ hmw hj' hD hY' hold)
  exact hchain.thin_of_choices hm hγ hγκ hS hb ht hs hrows

end Michael.Internal
