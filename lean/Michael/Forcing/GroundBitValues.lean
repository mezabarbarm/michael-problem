module

public import Michael.Forcing.GroundTrace
public import Michael.Forcing.GroundClosure

/-!
# Internal names for subsets of a checked set

A graph assigns a regular value to each member of X. In the extension
a new subset of the image of X is read by testing the image graph
against the internal generic. Every subset arises this way.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t X V W A B p : M}

def groundBits (P R X V : M) : Prop :=
  functionOn V X ∧ ∀ i A, graphAt V i A → groundRegular P R A

def groundBitsF (P R X V : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  functionOnF V X ⊓ allQ (allQ (impQ (graphAtF (l V) i A) (groundRegularF (l P) (l R) A)))

theorem realize_groundBits (P R X V : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBitsF P R X V).Realize a v ↔ groundBits (v P) (v R) (v X) (v V) := by
  simp only [groundBitsF,groundBits,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionOn,
    realize_groundRegular,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

def groundReadBits (X H V Y : M) : Prop :=
  ∀ i, belongs i Y ↔ belongs i X ∧ ∃ A, graphAt V i A ∧ ∃ p, belongs p H ∧ belongs p A

def groundReadBitsF (X H V Y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let i := Fin.last n
  let A := Fin.last (n+1)
  let p := Fin.last (n+2)
  allQ (iffQ (belongsF i Y.castSucc) (belongsF i X.castSucc ⊓
    exQ (graphAtF (l V) i.castSucc A ⊓
      exQ (belongsF p (l H).castSucc ⊓ belongsF p A.castSucc))))

theorem realize_groundReadBits (X H V Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundReadBitsF X H V Y).Realize a v ↔ groundReadBits (v X) (v H) (v V) (v Y) := by
  simp only [groundReadBitsF,groundReadBits,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

def groundBitAgree (R p V W : M) : Prop :=
  ∀ i A B, graphAt V i A → graphAt W i B → ∀ r, graphAt R r p → (belongs r A ↔ belongs r B)

def groundBitAgreeF (R p V W : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let A := (Fin.last (n+1)).castSucc
  let B := Fin.last (n+2)
  let r := Fin.last (n+3)
  allQ (allQ (allQ (impQ (graphAtF (l V) i A) (impQ (graphAtF (l W) i B)
    (allQ (impQ (graphAtF (l R).castSucc r (l p).castSucc)
      (iffQ (belongsF r A.castSucc) (belongsF r B.castSucc))))))))

theorem realize_groundBitAgree (R p V W : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBitAgreeF R p V W).Realize a v ↔ groundBitAgree (v R) (v p) (v V) (v W) := by
  simp only [groundBitAgreeF,groundBitAgree,allQ,impQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_iff,realize_belongs,realize_graphAt,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem ground_read_bits (X H V : M) : ∃! Y, groundReadBits X H V Y := by
  obtain ⟨Y,hY⟩ := ground_separate X
    (exQ (graphAtF 0 2 3 ⊓ exQ (belongsF 4 1 ⊓ belongsF 4 3))) ![V,H]
  have hy : groundReadBits X H V Y := by
    intro i
    simp only [hY,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  exact ⟨Y,hy,fun _ h => extensionality fun i => (h i).trans (hy i).symm⟩

namespace GroundGeneric

variable {G : Set M} (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_embeds (h : embeds A B) : embeds (hg.embed ho A) (hg.embed ho B) := by
  obtain ⟨f,hf,hi⟩ := h
  refine ⟨_,hg.embed_function ho hf,?_⟩
  rintro x y z ⟨hx,hy⟩
  obtain ⟨a,b,h,rfl,rfl⟩ := (hg.graph_embed_iff ho f x z).mp hx
  obtain ⟨c,d,h',rfl,e⟩ := (hg.graph_embed_iff ho f y _).mp hy
  obtain rfl := hg.embed_injective ho e
  exact congrArg (hg.embed ho) (hi a c b ⟨h,h'⟩)

theorem bits_of_subset {Y : hg.Extension ho.preorder} (hy : isSubset Y (hg.embed ho X)) :
    ∃ V, groundBits P R X V ∧
      ∀ H : hg.Extension ho.preorder, (∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p) →
        groundReadBits (hg.embed ho X) H (hg.embed ho V) Y := by
  obtain ⟨y,rfl⟩ := hg.interpret_surjective ho.preorder Y
  obtain ⟨D,V,hV,he⟩ := ground_function X (groundMemberValueF 0 1 2 3 4 5)
    ![P,R,t,y.val] (by
      intro i _
      simp only [realize_groundMemberValue]
      exact ground_member_value ho y.val i)
  simp only [realize_groundMemberValue] at he
  have hf : functionOn V X := ⟨D,hV.1⟩
  have eq (i A : M) (hA : graphAt V i A) : groundMemberValue P R t y.val i A :=
    (he i (hf.domain hA) A).mp hA
  refine ⟨V,⟨hf,fun i A hA => (eq i A hA).regular ho⟩,fun H hH u => ⟨?_,?_⟩⟩
  · intro hu
    have hx := hy u hu
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho u X).mp hx
    obtain ⟨A,hA,_⟩ := hf.entry hi
    obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho.preorder (ho.check i) y).mp hu
    exact ⟨hx,_,(hg.embed_graph ho V i A).mpr hA,_,(hH _).mpr ⟨p,hp,rfl⟩,
      (hg.embed_mem ho p A).mpr (((eq i A hA).at_iff ho p).mpr hm)⟩
  · rintro ⟨_,A,ha,r,hr,hrA⟩
    obtain ⟨i,B,hB,rfl,rfl⟩ := (hg.graph_embed_iff ho V u A).mp ha
    obtain ⟨p,hp,rfl⟩ := (hH r).mp hr
    exact (hg.interpret_mem ho.preorder (ho.check i) y).mpr
      ⟨p,hp,((eq i B hB).at_iff ho p).mp ((hg.embed_mem ho p B).mp hrA)⟩

theorem bits_transfer (hv : groundBits P R X V) (hw : groundBits P R X W)
    (hp : p ∈ G) (he : groundBitAgree R p V W)
    {H Y : hg.Extension ho.preorder} (hH : ∀ u, belongs u H ↔ ∃ p ∈ G, u = hg.embed ho p)
    (hy : groundReadBits (hg.embed ho X) H (hg.embed ho V) Y) :
    groundReadBits (hg.embed ho X) H (hg.embed ho W) Y := by
  have transfer {V W : M} (hv : groundBits P R X V) (hw : groundBits P R X W)
      (he : groundBitAgree R p V W) (u : hg.Extension ho.preorder)
      (h : ∃ A, graphAt (hg.embed ho V) u A ∧ ∃ r, belongs r H ∧ belongs r A) :
      ∃ B, graphAt (hg.embed ho W) u B ∧ ∃ r, belongs r H ∧ belongs r B := by
    obtain ⟨A,ha,r,hr,hrA⟩ := h
    obtain ⟨i,a,hva,rfl,rfl⟩ := (hg.graph_embed_iff ho V u A).mp ha
    obtain ⟨q,hq,rfl⟩ := (hH r).mp hr
    obtain ⟨b,hwb,_⟩ := hw.1.entry (hv.1.domain hva)
    obtain ⟨s,hs,hsp,hsq⟩ := hg.directed hp hq
    have hsa := (hv.2 i a hva).1.2 q s hsq ((hg.embed_mem ho q a).mp hrA)
    exact ⟨_,(hg.embed_graph ho W i b).mpr hwb,_,(hH _).mpr ⟨s,hs,rfl⟩,
      (hg.embed_mem ho s b).mpr ((he i a b hva hwb s hsp).mp hsa)⟩
  intro u
  refine (hy u).trans (and_congr_right fun _ => ⟨transfer hv hw he u,transfer hw hv ?_ u⟩)
  exact fun i b a hb ha s hsp => (he i a b ha hb s hsp).symm

end GroundGeneric
end Michael.Internal
