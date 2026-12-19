module

public import Michael.Forcing.GroundEmbeddings
public import Michael.Forcing.GroundRecursion

/-!
# Products and injections on pairs in the ground structure
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {A B C D E F : M}

def groundProduct (D A B : M) : Prop :=
  ∀ p, belongs p D ↔ ∃ x, belongs x A ∧ ∃ y, belongs y B ∧ pairCode p x y

def groundProductF (D A B : Fin n) : Code n :=
  let x := Fin.last (n+1)
  let y := Fin.last (n+2)
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (exQ (belongsF x A.castSucc.castSucc ⊓
      exQ (belongsF y B.castSucc.castSucc.castSucc ⊓
        pairCodeF (Fin.last n).castSucc.castSucc x.castSucc y))))

theorem realize_groundProduct (D A B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundProductF D A B).Realize a v ↔ groundProduct (v D) (v A) (v B) := by
  simp only [groundProductF, groundProduct, allQ, exQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_pairCode, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_product (A B : M) : ∃! D, groundProduct D A B := by
  obtain ⟨D,hD⟩ := ground_graph A B (sameF 0 0) (default : Fin 0 → M)
  simp only [realize_same, true_and] at hD
  have h : groundProduct D A B := hD
  exact ⟨D,h,fun E he => extensionality fun p => (he p).trans (h p).symm⟩

/-- Supply a first-order rule for pairs of inputs. The internal graph
on the product is built from this rule using Replacement. -/
theorem groundProduct.injection (hD : groundProduct D A B) (E : M) (φ : Code (n+3))
    (v : Fin n → M) (r : M → M → M → Prop)
    (hr : ∀ x y z, groundStep φ v x y z ↔ r x y z)
    (ht : ∀ x, belongs x A → ∀ y, belongs y B → ∃! z, r x y z)
    (hb : ∀ x, belongs x A → ∀ y, belongs y B → ∀ z, r x y z → belongs z E)
    (hi : ∀ x, belongs x A → ∀ y, belongs y B → ∀ x', belongs x' A → ∀ y', belongs y' B →
      ∀ z, r x y z → r x' y' z → x = x' ∧ y = y') :
    embeds D E := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc.castSucc
  let z := (Fin.last (n+1)).castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc
  let y := Fin.last (n+3)
  let ψ := exQ (exQ (pairCodeF p x y ⊓
      groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b x) y) z)))
  refine ground_injection D E ψ v (fun p z => ∃ x y, pairCode p x y ∧ r x y z) ?_ ?_ ?_ ?_
  · intro q w
    have hw (j k : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v q) w) j) k ∘ b = v := by
      funext t
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [ψ,p,x,y,z,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,Fin.snoc_castSucc,hw]
    exact exists_congr fun j => exists_congr fun k => and_congr_right fun _ => hr j k w
  · intro p hp
    obtain ⟨x,hx,y,hy,hp⟩ := (hD p).mp hp
    obtain ⟨z,hz,hu⟩ := ht _ hx _ hy
    refine ⟨z,⟨x,y,hp,hz⟩,?_⟩
    rintro t ⟨x',y',he,ht'⟩
    obtain ⟨rfl,rfl⟩ := hp.inj he
    exact hu t ht'
  · rintro p hp z ⟨x,y,he,hr'⟩
    obtain ⟨_,hx,_,hy,hp⟩ := (hD p).mp hp
    obtain ⟨rfl,rfl⟩ := he.inj hp
    exact hb _ hx _ hy z hr'
  · rintro p hp q hq z ⟨x,y,he,hr⟩ ⟨x',y',he',hr'⟩
    obtain ⟨_,hx,_,hy,hp⟩ := (hD p).mp hp
    obtain ⟨_,hx',_,hy',hq⟩ := (hD q).mp hq
    obtain ⟨rfl,rfl⟩ := he.inj hp
    obtain ⟨rfl,rfl⟩ := he'.inj hq
    obtain ⟨rfl,rfl⟩ := hi _ hx _ hy _ hx' _ hy' _ hr hr'
    exact he.unique he'

theorem groundProduct.embeds (hD : groundProduct D A B) (hE : groundProduct E C F)
    (ha : Internal.embeds A C) (hb : Internal.embeds B F) : Internal.embeds D E := by
  obtain ⟨f,hf,hfi⟩ := ha
  obtain ⟨g,hg,hgi⟩ := hb
  refine hD.injection E (exQ (exQ (graphAtF 0 2 5 ⊓
    (graphAtF 1 3 6 ⊓ pairCodeF 4 5 6)))) ![f,g]
    (fun x y z => ∃ a b, graphAt f x a ∧ graphAt g y b ∧ pairCode z a b) ?_ ?_ ?_ ?_
  · intro x y z
    simp only [groundStep,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_pairCode]
    rfl
  · intro x hx y hy
    obtain ⟨a,_,ha,hu⟩ := hf.2 _ hx
    obtain ⟨b,_,hb,hv⟩ := hg.2 _ hy
    obtain ⟨q,hq⟩ := pairCode_exists a b
    refine ⟨q,⟨a,b,ha,hb,hq⟩,?_⟩
    rintro z ⟨u,v,hxu,hyv,hz⟩
    obtain rfl := hu u hxu
    obtain rfl := hv v hyv
    exact hz.unique hq
  · rintro x hx y hy z ⟨a,b,ha,hb,hz⟩
    exact (hE z).mpr ⟨a,hf.value hx ha,b,hg.value hy hb,hz⟩
  · rintro x _ y _ x' _ y' _ z ⟨a,b,ha,hb,hz⟩ ⟨a',b',ha',hb',hz'⟩
    obtain ⟨rfl,rfl⟩ := hz.inj hz'
    exact ⟨hfi _ _ _ ⟨ha,ha'⟩,hgi _ _ _ ⟨hb,hb'⟩⟩

end Michael.Internal
