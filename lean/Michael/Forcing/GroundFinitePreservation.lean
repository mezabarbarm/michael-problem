module

public import Michael.Forcing.GroundRealTrace
public import Michael.Forcing.GroundSequences

/-! # Finite sequences in arbitrary generic extensions

The induction is performed over the omega of the extension, with the checked
ground sequence set as a parameter. It does not require standard natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w A L : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem reflect_function {f X Y : M}
    (hf : functionGraph (hg.embed ho f) (hg.embed ho X) (hg.embed ho Y)) :
    functionGraph f X Y := by
  constructor
  · intro p hp
    obtain ⟨x,hx,y,hy,hpair⟩ := hf.1 _ ((hg.embed_mem ho p f).mpr hp)
    obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x X).mp hx
    obtain ⟨y,hy0,rfl⟩ := (hg.belongs_embed_iff ho y Y).mp hy
    exact ⟨x,hx0,y,hy0,(hg.embed_pair ho p x y).mp hpair⟩
  · intro x hx
    obtain ⟨y,hy,hxy,hu⟩ := hf.2 _ ((hg.embed_mem ho x X).mpr hx)
    obtain ⟨y,hy0,rfl⟩ := (hg.belongs_embed_iff ho y Y).mp hy
    refine ⟨y,hy0,(hg.embed_graph ho f x y).mp hxy,?_⟩
    intro z hz
    exact hg.embed_injective ho (hu _ ((hg.embed_graph ho f x z).mpr hz))

theorem embed_function_iff (f X Y : M) :
    functionGraph (hg.embed ho f) (hg.embed ho X) (hg.embed ho Y) ↔
      functionGraph f X Y :=
  ⟨hg.reflect_function ho,hg.embed_function ho⟩

theorem embed_sequences (hw : omegaSet w) (hL : groundSequences L A w) :
    groundSequences (hg.embed ho L) (hg.embed ho A) (hg.embed ho w) := by
  let _ := hg.zfc ho
  let φ : Code 3 := allQ (impQ (functionGraphF 3 2 0) (belongsF 3 1))
  have hφ (i : hg.Extension ho.preorder) :
      φ.Realize default (Fin.snoc ![hg.embed ho A,hg.embed ho L] i) ↔
        ∀ f, functionGraph f i (hg.embed ho A) → belongs f (hg.embed ho L) := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_functionGraph,realize_belongs]
    rfl
  have ind := ground_omega_induction (hg.embed_omega ho hw) φ
    ![hg.embed ho A,hg.embed ho L]
  have finite_old : ∀ i, belongs i (hg.embed ho w) →
      ∀ f, functionGraph f i (hg.embed ho A) → belongs f (hg.embed ho L) := by
    have h := ind (fun i hi => (hφ i).mpr (by
      intro f hf
      have he : isEmptySet f := fun p hp => by
        obtain ⟨x,hx,_,_,_⟩ := hf.1 p hp
        exact hi x hx
      obtain ⟨e,_,he0⟩ := hw.1.1
      rw [he.unique (hg.embed_empty ho he0)]
      exact (hg.embed_mem ho e L).mpr (hL.empty hw he0)))
      (fun i hi ih j hj => (hφ j).mpr (by
        intro f hf
        obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
        obtain ⟨j0,hj0,hs⟩ := hw.1.2 i hi0
        obtain rfl := hj.unique (hg.embed_successor ho hs)
        have hsub : isSubset (hg.embed ho i) (hg.embed ho j0) :=
          (hg.embed_subset ho i j0).mpr (fun x hx => (hs x).mpr (.inl hx))
        obtain ⟨g,hgfcn,hgf⟩ := ground_graph_restrict f (hg.embed ho i) (hg.embed ho A)
          (fun x hx => by
            obtain ⟨y,hy,hxy,_⟩ := hf.2 x (hsub x hx)
            exact ⟨y,hy,hxy⟩)
          (fun x hx _ _ => hf.single (hsub x hx))
        have hgL := (hφ _).mp ih g hgfcn
        obtain ⟨g0,hg0L,rfl⟩ := (hg.belongs_embed_iff ho g L).mp hgL
        have hg0 := hg.reflect_function ho hgfcn
        have hii : belongs (hg.embed ho i) (hg.embed ho j0) :=
          (hg.embed_mem ho i j0).mpr ((hs i).mpr (.inr rfl))
        obtain ⟨a,ha,hfa,_⟩ := hf.2 _ hii
        obtain ⟨a,ha0,rfl⟩ := (hg.belongs_embed_iff ho a A).mp ha
        obtain ⟨h0,hh0,hgh,hha⟩ := ground_append_function hs hg0 ha0
        have hh := hg.embed_function ho hh0
        have hgh' := (hg.embed_subset ho g0 h0).mpr hgh
        have common (x : hg.Extension ho.preorder) (hx : belongs x (hg.embed ho j0)) :
            ∃ z, graphAt f x z ∧ graphAt (hg.embed ho h0) x z := by
          obtain ⟨k,hk,rfl⟩ := (hg.belongs_embed_iff ho x j0).mp hx
          rcases (hs k).mp hk with hk | he
          · obtain ⟨z,_,hz,_⟩ := hgfcn.2 _ ((hg.embed_mem ho k i).mpr hk)
            exact ⟨z,hz.mono hgf,hz.mono hgh'⟩
          · subst k
            exact ⟨hg.embed ho a,hfa,(hg.embed_graph ho h0 i a).mpr hha⟩
        have heq : f = hg.embed ho h0 := by
          apply (show functionOn f (hg.embed ho j0) from ⟨_,hf⟩).ext ⟨_,hh⟩
          intro x hx y
          obtain ⟨z,hfz,hhz⟩ := common x hx
          exact ⟨fun hy => (hf.single hx hfz hy) ▸ hhz,
            fun hy => (hh.single hx hhz hy) ▸ hfz⟩
        rw [heq]
        exact (hg.embed_mem ho h0 L).mpr ((hL h0).mpr ⟨j0,hj0,hh0⟩)))
    exact fun i hi => (hφ i).mp (h i hi)
  intro f
  constructor
  · intro hf
    obtain ⟨f0,hf0,rfl⟩ := (hg.belongs_embed_iff ho f L).mp hf
    obtain ⟨i,hi,hfi⟩ := (hL f0).mp hf0
    exact ⟨hg.embed ho i,(hg.embed_mem ho i w).mpr hi,hg.embed_function ho hfi⟩
  · rintro ⟨i,hi,hfi⟩
    exact finite_old i hi f hfi

end Michael.Internal.GroundGeneric
