module

public import Michael.Forcing.GroundSequences

/-! # Internal function spaces and finite product coordinates -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFunctions (X A B : M) : Prop := ∀ f, belongs f X ↔ functionGraph f A B

def groundFunctionsF (X A B : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) X.castSucc)
    (functionGraphF (Fin.last n) A.castSucc B.castSucc))

theorem realize_groundFunctions (X A B : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFunctionsF X A B).Realize e v ↔ groundFunctions (v X) (v A) (v B) := by
  simp only [groundFunctionsF,groundFunctions,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_functionGraph,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundLastCode (i A f p : M) : Prop :=
  ∃ g y, functionGraph g i A ∧ isSubset g f ∧ graphAt f i y ∧ pairCode p g y

def groundLastCodeF (i A f p : Fin n) : Code n :=
  exQ (exQ (functionGraphF (Fin.last n).castSucc i.castSucc.castSucc A.castSucc.castSucc ⊓
    (isSubsetF (Fin.last n).castSucc f.castSucc.castSucc ⊓
      (graphAtF f.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)) ⊓
        pairCodeF p.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundLastCode (i A f p : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLastCodeF i A f p).Realize e v ↔ groundLastCode (v i) (v A) (v f) (v p) := by
  simp only [groundLastCodeF,groundLastCode,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_functionGraph,realize_isSubset,realize_graphAt,
    realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {X A B i j S W f g p : M}

theorem ground_functions (A B : M) : ∃! X, groundFunctions X A B := by
  obtain ⟨D,hD⟩ := ground_pair_bound A B
  obtain ⟨P,hP⟩ := ground_powerset D
  obtain ⟨X,hX⟩ := ground_separate P (functionGraphF 2 0 1) ![A,B]
  have hx : groundFunctions X A B := by
    intro f
    simp only [hX,realize_functionGraph]
    refine ⟨And.right,fun hf => ⟨(hP f).mpr ?_,hf⟩⟩
    intro p hp
    obtain ⟨x,hx,y,hy,hpair⟩ := hf.1 p hp
    exact hD x hx y hy p hpair
  exact ⟨X,hx,fun Y hy => extensionality fun f => (hy f).trans (hx f).symm⟩

theorem groundLastCode.existsUnique (hs : isSuccessor i j) (hf : functionGraph f j A) :
    ∃! p, groundLastCode i A f p := by
  have hi : isSubset i j := fun x hx => (hs x).mpr (.inl hx)
  obtain ⟨g,hg,hgf⟩ := ground_graph_restrict f i A (fun x hx => by
    obtain ⟨y,hy,hxy,_⟩ := hf.2 x (hi x hx)
    exact ⟨y,hy,hxy⟩) (fun x hx _ _ => hf.single (hi x hx))
  obtain ⟨y,_,hy,hu⟩ := hf.2 i ((hs i).mpr (.inr rfl))
  obtain ⟨p,hp⟩ := pairCode_exists g y
  refine ⟨p,⟨g,y,hg,hgf,hy,hp⟩,?_⟩
  rintro p' ⟨g',y',hg',hgf',hy',hp'⟩
  have hr : groundRestriction g f i := ⟨⟨A,hg⟩,hgf⟩
  obtain rfl := (show groundRestriction g' f i from ⟨⟨A,hg'⟩,hgf'⟩).unique ⟨A,hf⟩ hr
  obtain rfl := hu y' hy'
  exact hp'.unique hp

theorem groundLastCode.injective (hs : isSuccessor i j)
    (hf : functionGraph f j A) (hg : functionGraph g j A)
    (hp : groundLastCode i A f p) (hq : groundLastCode i A g p) : f = g := by
  obtain ⟨r,y,hr,hrf,hy,hpair⟩ := hp
  obtain ⟨r',y',hr',hrg,hy',hpair'⟩ := hq
  obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
  have hrf' : groundRestriction r f i := ⟨⟨A,hr⟩,hrf⟩
  have hrg' : groundRestriction r g i := ⟨⟨A,hr'⟩,hrg⟩
  apply (show functionOn f j from ⟨A,hf⟩).ext ⟨A,hg⟩
  intro x hx z
  rcases (hs x).mp hx with hx | he
  · exact (hrf'.at_iff ⟨A,hf⟩ hx z).symm.trans (hrg'.at_iff ⟨A,hg⟩ hx z)
  · subst x
    refine ⟨fun h => ?_,fun h => ?_⟩
    · exact hf.single ((hs i).mpr (.inr rfl)) hy h ▸ hy'
    · exact hg.single ((hs i).mpr (.inr rfl)) hy' h ▸ hy

theorem groundFunctions.successor_embeds (hs : isSuccessor i j)
    (hX : groundFunctions X j A) (hS : groundFunctions S i A)
    (hW : groundProduct W S A) : embeds X W := by
  refine ground_injection X W (groundLastCodeF 0 1 2 3) ![i,A] (groundLastCode i A)
    (fun _ _ => realize_groundLastCode _ _ _ _ _ _)
    (fun f hf => groundLastCode.existsUnique hs ((hX f).mp hf)) ?_ ?_
  · rintro f hf p ⟨g,y,hg,_,hy,hp⟩
    exact (hW p).mpr ⟨g,(hS g).mpr hg,y,((hX f).mp hf).value ((hs i).mpr (.inr rfl)) hy,hp⟩
  · intro f hf g hg p hp hq
    exact hp.injective hs ((hX f).mp hf) ((hX g).mp hg) hq

end Michael.Internal
