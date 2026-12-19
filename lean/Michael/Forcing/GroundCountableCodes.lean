module

public import Michael.Forcing.GroundPrefixCover

/-!
# Counting the codes for families of prefix decisions

A countable sequence of elements of a set of size at most omega one is
read as a subset of omega times omega. The range operation then covers
all nonempty countable subsets. These are internal graphs and codes.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P w K κ I C A B X D E f g e W : M}

def groundColumnCode (w e f W : M) : Prop :=
  ∀ p, belongs p W ↔ ∃ i, belongs i w ∧ ∃ j, belongs j w ∧
    (∃ y S, graphAt f i y ∧ graphAt e y S ∧ belongs j S) ∧ pairCode p i j

def groundColumnCodeF (w e f W : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let r := fun k : Fin (n+3) => k.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc
  let j := Fin.last (n+2)
  let y := (Fin.last (n+3)).castSucc
  let S := Fin.last (n+4)
  allQ (iffQ (belongsF (Fin.last n) W.castSucc)
    (exQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc ⊓
      exQ (belongsF j (l w) ⊓ (exQ (exQ (graphAtF (r (l f)) (r i) y ⊓
        (graphAtF (r (l e)) y S ⊓ belongsF (r j) S))) ⊓ pairCodeF p i j)))))

theorem realize_groundColumnCode (w e f W : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundColumnCodeF w e f W).Realize a v ↔ groundColumnCode (v w) (v e) (v f) (v W) := by
  simp only [groundColumnCodeF,groundColumnCode,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_pairCode,realize_graphAt,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem ground_column_code (w e f : M) : ∃! W, groundColumnCode w e f W := by
  obtain ⟨W,hW⟩ := ground_graph w w
    (exQ (exQ (graphAtF 0 2 4 ⊓ (graphAtF 1 4 5 ⊓ belongsF 3 5)))) ![f,e]
  have h : groundColumnCode w e f W := by
    intro p
    simp only [hW,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  exact ⟨W,h,fun _ h' => extensionality fun p => (h' p).trans (h p).symm⟩

theorem groundColumnCode.column (h : groundColumnCode w e f W) (hp : powerSet P w)
    (hf : functionGraph f w A) (he : functionGraph e A P)
    {i y S : M} (hi : belongs i w) (hy : graphAt f i y) (hs : graphAt e y S) (j : M) :
    belongs j S ↔ graphAt W i j := by
  constructor
  · intro hj
    obtain ⟨p,hp'⟩ := pairCode_exists i j
    have hjw := (hp S).mp (he.value (hf.value hi hy) hs) j hj
    exact ⟨p,(h p).mpr ⟨i,hi,j,hjw,⟨y,S,hy,hs,hj⟩,hp'⟩,hp'⟩
  · rintro ⟨p,hp',hp''⟩
    obtain ⟨_,_,_,_,⟨y',S',hy',hs',hj⟩,hpair⟩ := (h p).mp hp'
    obtain ⟨rfl,rfl⟩ := hp''.inj hpair
    obtain rfl := hf.single hi hy hy'
    exact (he.single (hf.value hi hy) hs' hs) ▸ hj

theorem groundColumnCode.injective (h : groundColumnCode w e f W) (h' : groundColumnCode w e g W)
    (hp : powerSet P w) (he : injectiveGraph e A P)
    (hf : functionGraph f w A) (hg : functionGraph g w A) : f = g := by
  have ff : functionOn f w := ⟨A,hf⟩
  have gg : functionOn g w := ⟨A,hg⟩
  apply ff.ext gg
  intro i hi z
  obtain ⟨x,hx,hix,_⟩ := hf.2 i hi
  obtain ⟨y,hy,hiy,_⟩ := hg.2 i hi
  obtain ⟨S,_,hs,_⟩ := he.1.2 x hx
  obtain ⟨T,_,ht,_⟩ := he.1.2 y hy
  have eq : S = T := extensionality fun j => (h.column hp hf he.1 hi hix hs j).trans
    (h'.column hp hg he.1 hi hiy ht j).symm
  subst T
  obtain rfl := he.2 _ _ _ ⟨hs,ht⟩
  exact ⟨fun h => (hf.single hi hix h) ▸ hiy,fun h => (hg.single hi hiy h) ▸ hix⟩

theorem groundIndexSystem.countable_functions (h : groundIndexSystem w P K κ I C)
    (ha : embeds A K) (hx : groundFunctions X w A) : embeds X K := by
  obtain ⟨e,he⟩ := ha.trans h.intoPowers
  obtain ⟨D,hd,hw⟩ := h.omega.indexSize.2
  obtain ⟨Q,hq⟩ := ground_powerset D
  apply embeds.trans _ (h.powersets_small hw hq)
  refine ground_injection X Q (groundColumnCodeF 0 1 2 3) ![w,e] (groundColumnCode w e)
    (fun _ _ => realize_groundColumnCode _ _ _ _ _ _) (fun f _ => ground_column_code w e f)
    ?_ (fun f hf g hg _ h' h'' => h'.injective h'' h.powers he ((hx f).mp hf) ((hx g).mp hg))
  intro f _ W hW
  apply (hq _).mpr
  intro p hp
  obtain ⟨i,hi,j,hj,_,hpair⟩ := (hW p).mp hp
  exact (hd p).mpr ⟨i,hi,j,hj,hpair⟩

/-- No uniform coding hypothesis on the family is needed. -/
theorem groundIndexSystem.countable_subsets (h : groundIndexSystem w P K κ I C)
    (ha : embeds A K) (hx : ∀ S, belongs S X → isSubset S A ∧ embeds S w) : embeds X K := by
  obtain ⟨D,hd,_⟩ := ground_functions w A
  obtain ⟨Y,F,hF,hf⟩ := ground_function D (groundRangeF 0 1) (default : Fin 0 → M) (by
    intro f hfd
    simp only [realize_groundRange]
    exact (show functionOn f w from ⟨A,(hd f).mp hfd⟩).range)
  simp only [realize_groundRange] at hf
  obtain ⟨z,_,hz⟩ := h.omega.1.1
  refine h.size.adjoin (x := z) (hF.reverse.trans (h.countable_functions ha hd)) ?_
  intro S hS
  obtain ⟨hs,hs'⟩ := hx S hS
  by_cases he : ∃ x, belongs x S
  · obtain ⟨x,hx⟩ := he
    obtain ⟨f,hf'⟩ := hs'.surjection hx
    have hfd := (hd f).mpr (hf'.1.widen hs)
    have hr : groundRange f S := by
      intro y
      constructor
      · intro hy
        obtain ⟨i,_,hi⟩ := hf'.2 y hy
        exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩
        exact hf'.1.value ((show functionOn f w from ⟨S,hf'.1⟩).domain hi) hi
    exact .inl (hF.1.value hfd ((hf f hfd S).mpr hr))
  · exact .inr ((show isEmptySet S from fun x hx => he ⟨x,hx⟩).unique hz)

end Michael.Internal
