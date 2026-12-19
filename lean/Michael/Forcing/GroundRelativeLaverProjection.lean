module

public import Michael.Forcing.GroundRelativeLaver
public import Michael.Forcing.GroundCapturedFunctions

/-!
# Localizing decisions about a projection inside the generic filter

A definable property of the prefix extension can take the check of a
longer condition r as a parameter. To meet such a property in the
longer filter the *set* of good conditions is formed in the old model.
This is the density argument needed after a local relative Laver proof.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π s : M} {H : Set M} {n : ℕ}

theorem forcingOrder.filter_name (ho : forcingOrder P R b) :
    ∃ U : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G) a,
      belongs (hg.embed ho a) (hg.interpret ho.preorder U) ↔ a ∈ G := by
  obtain ⟨u,hu,h⟩ := ho.generic_name
  refine ⟨⟨u,hu⟩,fun G hg a => ?_⟩
  rw [hg.belongs_iff_entry ho.preorder]
  constructor
  · rintro ⟨p,hp,z,hz,e⟩
    obtain rfl := (hg.checked_eq ho (ho.checked a) (((h _ _).mp hz).2)).mp e
    exact hp
  · intro ha
    exact ⟨a,ha,_,(h _ _).mpr ⟨hg.domain ha,ho.checked a⟩,rfl⟩

/-- The property can depend on the image of r in the longer order,
not only on its prefix. -/
theorem GroundProjection.test_set (ho : forcingOrder P R b) (L π s S : M)
    (φ : Code (n+1)) (v : Fin n → GroundName P) :
    ∃ D, ∀ r, belongs r D ↔ belongs r S ∧ graphAt L r s ∧
      ∃ a, graphAt π r a ∧
        groundForces P R φ a (Subtype.val ∘ (Fin.snoc v (ho.check r))) := by
  let u : Fin (n+6) → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Subtype.val ∘ v) P) R) b) L) π) s
  let i := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let j := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let k := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l := (Fin.last (n+3)).castSucc.castSucc.castSucc
  let t := (Fin.last (n+4)).castSucc.castSucc.castSucc
  let z := (Fin.last (n+5)).castSucc
  let r := Fin.last (n+6)
  let a := Fin.last (n+7)
  let c := Fin.last (n+8)
  let e : Fin (n+1) → Fin (n+9) := Fin.snoc
    (fun x : Fin n => x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) c
  obtain ⟨D,hD⟩ := ground_separate S (graphAtF l r z ⊓
    exQ (graphAtF t r.castSucc a ⊓ exQ (checkedNameF i k r.castSucc.castSucc c ⊓
      groundForcesF φ i j a.castSucc e))) u
  refine ⟨D,fun d => ?_⟩
  have eq (p x : M) : Fin.snoc (Fin.snoc (Fin.snoc u d) p) x ∘ e =
      Fin.snoc (Subtype.val ∘ v) x := by
    funext b
    refine Fin.lastCases ?_ (fun y => ?_) b <;>
      simp only [Function.comp_apply,e,c,u,Fin.snoc_last,Fin.snoc_castSucc]
  simp only [hD,BoundedFormula.realize_inf,realize_graphAt,exQ,BoundedFormula.realize_ex,
    realize_checkedName,realize_groundForces,eq,Fin.comp_snoc]
  simp only [u,i,j,k,l,t,z,r,a,c,Fin.snoc_last,Fin.snoc_castSucc]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun p =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,hx,hf⟩
    rw [hx.unique (ho.checked d)] at hf
    exact hf
  · exact fun h => ⟨_,ho.checked d,h⟩

theorem GroundProjection.meet_formula [Countable M] (hπ : GroundProjection π S L P R)
    (ho : forcingOrder P R b) (hl : preorderOn S L) (hh : GroundGeneric S L H)
    (hs : s ∈ H) (φ : Code (n+1)) (v : Fin n → GroundName P)
    (hd : ∀ q, belongs q S → graphAt L q s → ∃ r a, graphAt L r q ∧ graphAt π r a ∧
      ∀ (G : Set M) (hg : GroundGeneric P R G), a ∈ G →
        φ.Realize default (Fin.snoc (hg.interpret ho.preorder ∘ v) (hg.embed ho r))) :
    let hg := hh.project hl hπ
    ∃ r ∈ H, graphAt L r s ∧
      φ.Realize default (Fin.snoc (hg.interpret ho.preorder ∘ v) (hg.embed ho r)) := by
  obtain ⟨D,hD⟩ := GroundProjection.test_set ho L π s S φ v
  obtain ⟨r,hr,hrD⟩ := hh.local_meet hl hs D (by
    intro q hq hqs
    obtain ⟨r,a,hrq,hra,he⟩ := hd q hq hqs
    have hrS := (hl.2.1 _ _ hrq).1
    refine ⟨r,hrq,(hD r).mpr ⟨hrS,hl.2.2 _ _ _ hrq hqs,a,hra,?_⟩⟩
    apply (groundForces_iff_generics ho.preorder (hπ.graph.value hrS hra) φ
      (Fin.snoc v (ho.check r))).mpr
    intro G hg ha
    rw [Fin.comp_snoc]
    exact he G hg ha)
  obtain ⟨_,hrs,a,hra,hf⟩ := (hD r).mp hrD
  have he := ((hh.project hl hπ).truth ho.preorder φ (Fin.snoc v (ho.check r))).mpr
    ⟨a,⟨r,hr,hra⟩,hf⟩
  rw [Fin.comp_snoc] at he
  exact ⟨r,hr,hrs,he⟩

end Michael.Internal
