module

public import Michael.Forcing.GroundMichaelPositive
public import Michael.Forcing.GroundSequenceSize
public import Michael.Forcing.GroundPathWidth
public import Michael.Forcing.GroundFiniteUnions

/-! # Internal pointwise bound from cuts on all finite prefixes

If every branch of A stays below a prescribed threshold at each of
its initial segments, find one pointwise strict bound in the model.
The induction on the length of a prefix is an internal induction. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D i j k l s t x y z u r d : M}

def groundAfterCut (s i m x : M) : Prop :=
  isSubset s x ∧ ∃ u, graphAt x i u ∧ belongs m u

def groundAfterCutF {n : ℕ} (s i m x : Fin n) : Code n :=
  isSubsetF s x ⊓ exQ (graphAtF x.castSucc i.castSucc (Fin.last n) ⊓
    belongsF m.castSucc (Fin.last n))

theorem realize_groundAfterCut {n : ℕ} (s i m x : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundAfterCutF s i m x).Realize e v ↔ groundAfterCut (v s) (v i) (v m) (v x) := by
  simp only [groundAfterCutF,groundAfterCut,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_isSubset,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem ground_cut_bound (hw : omegaSet w) (hS : groundSequences S w w)
    (hA : ∀ f, belongs f A → functionGraph f w w)
    (ht : functionGraph t S w)
    (h : ∀ s i, belongs i w → functionGraph s i w →
      ∀ m, graphAt t s m → ∀ f, belongs f A → ¬groundAfterCut s i m f) :
    ∃ g, functionGraph g w w ∧ ∀ f, belongs f A →
      ∀ i, belongs i w → ∀ u v, graphAt f i u → graphAt g i v → belongs u v := by
  let φ : Code 3 := exQ (belongsF 3 0 ⊓ allQ (impQ (belongsF 4 1) (groundValuesBoundF 4 2 3)))
  have ind := ground_omega_induction hw φ ![w,A]
  simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
    realize_groundValuesBound] at ind
  have bound : ∀ i, belongs i w → ∃ k, belongs k w ∧ ∀ f, belongs f A → groundValuesBound f i k := by
    apply ind
    · intro i hi
      obtain ⟨k,hk,_⟩ := hw.1.1
      exact ⟨k,hk,fun _ _ x _ hx _ => (hi x hx).elim⟩
    · rintro i hi ⟨k,hk,hik⟩ j hj
      obtain ⟨D,hD,_⟩ := ground_functions i k
      have fd := groundFunctions.finite hw ⟨k,hk,embeds.refl k⟩ hi hD
      have sd : isSubset D S := fun s hs => (hS s).mpr
        ⟨i,hi,((hD s).mp hs).widen (hw.transitive k hk)⟩
      obtain ⟨b,hb,htb⟩ := groundFinite.values_bounded_on hw fd ht sd
      obtain ⟨l,hl,hkl,hbl⟩ := hw.bound_step hk hb
      refine ⟨l,hl,?_⟩
      intro f hf n u hn hnu
      rcases (hj n).mp hn with hn | en
      · exact hkl _ (hik _ hf n u hn hnu)
      subst n
      have hfw := hA f hf
      obtain ⟨s,hs,hsf⟩ := ground_graph_restrict f i k (fun x hx => by
        obtain ⟨y,_,hxy,_⟩ := hfw.2 x (hw.transitive i hi x hx)
        exact ⟨y,hik _ hf x y hx hxy,hxy⟩)
        (fun x hx _ _ => hfw.single (hw.transitive i hi x hx))
      have hsD := (hD s).mpr hs
      obtain ⟨m,hm,hsm,_⟩ := ht.2 s (sd s hsD)
      have hml := (hw.member_ordinal hl).1 b hbl m (htb s m hsD hsm)
      rcases ground_ordinal_compare (hw.member_ordinal (hfw.value hi hnu)) (hw.member_ordinal hm)
        with e | e | e
      · exact (hw.member_ordinal hl).1 m hml u e
      · exact e.symm ▸ hml
      · exact (h s i hi (hs.widen (hw.transitive k hk)) m hsm f hf ⟨hsf,u,hnu,e⟩).elim
  let ψ : Code 4 := belongsF 3 0 ⊓ allQ (allQ (impQ
    (belongsF 4 1 ⊓ graphAtF 4 2 5) (belongsF 5 3)))
  have hψ (i v : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![w,A] i) v) ↔
      belongs v w ∧ ∀ f u, belongs f A ∧ graphAt f i u → belongs u v := by
    simp only [ψ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨g,⟨Y,hy⟩,hg⟩ := ground_uniformize w ψ ![w,A] (by
    intro i hi
    obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
    obtain ⟨v,hv,hv'⟩ := bound j hj
    exact ⟨v,(hψ _ _).mpr ⟨hv,fun f u e => hv' f e.1 i u ((hij i).mpr (.inr rfl)) e.2⟩⟩)
  simp only [hψ] at hg
  exact ⟨g,hy.restrict_range (fun i v hiv => (hg _ _ hiv).1),
    fun f hf i _ u v hiu hiv => (hg i v hiv).2 _ _ ⟨hf,hiu⟩⟩

end Michael.Internal
