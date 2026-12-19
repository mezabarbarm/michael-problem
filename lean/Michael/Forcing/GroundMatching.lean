module

public import Michael.Forcing.GroundCoordinateLabels

/-!
# Matching countable sequences of conditions

Only the first sequence must be predense for its coordinate decisions.
Internal induction propagates agreement from earlier cuts to the next
coordinate. Regularity of the local comparison values is sufficient:
the letter on the left is held fixed while the earlier history varies.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R T C w B K κ I L i β f g p p' q : M}

def groundAtCompare (T i v p : M) : Prop :=
  ∀ a x y, groundRestriction a v i → graphAt v i x → graphAt p i y →
    groundComparison T i a x y

def groundAtCompareF (T i v p : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let a := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  allQ (allQ (allQ (impQ (groundRestrictionF a (l v) (l i))
    (impQ (graphAtF (l v) (l i) x) (impQ (graphAtF (l p) (l i) y)
      (groundComparisonF (l T) (l i) a x y))))))

theorem realize_groundAtCompare (T i v p : Fin n) (e : Empty → M) (a : Fin n → M) :
    (groundAtCompareF T i v p).Realize e a ↔ groundAtCompare (a T) (a i) (a v) (a p) := by
  simp only [groundAtCompareF,groundAtCompare,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundRestriction,realize_graphAt,
    realize_groundComparison,Fin.snoc_castSucc,Fin.snoc_last]

def groundListAgree (T R f g q i : M) : Prop :=
  ∀ n p p' v, graphAt f n p → graphAt g n p' → graphAt R v q →
    groundAtCompare T i v p → groundAtCompare T i v p'

def groundListAgreeF (T R f g q i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc
  let a := (Fin.last n).castSucc.castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc.castSucc
  let p' := (Fin.last (n+2)).castSucc
  let v := Fin.last (n+3)
  allQ (allQ (allQ (allQ (impQ (graphAtF (l f) a p) (impQ (graphAtF (l g) a p')
    (impQ (graphAtF (l R) v (l q)) (impQ (groundAtCompareF (l T) (l i) v p)
      (groundAtCompareF (l T) (l i) v p'))))))))

theorem realize_groundListAgree (T R f g q i : Fin n) (e : Empty → M) (a : Fin n → M) :
    (groundListAgreeF T R f g q i).Realize e a ↔
      groundListAgree (a T) (a R) (a f) (a g) (a q) (a i) := by
  simp only [groundListAgreeF,groundListAgree,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_groundAtCompare,
    Fin.snoc_castSucc,Fin.snoc_last]

/-- The decision on the first list is dense below q, with a common
label on the second list for every matched pair of entries. -/
def groundTwins (L R f g q β : M) : Prop :=
  ∀ n p p', graphAt f n p → graphAt g n p' → ∀ i, belongs i β → groundActive p' i →
    ∀ r, graphAt R r q → ∃ m d d' k, graphAt f m d ∧ graphAt g m d' ∧
      groundCompatible R r d ∧ groundCoordinateDecision L i p d k ∧
      groundCoordinateDecision L i p' d' k

theorem ground_agree_cut (h : ∀ i, belongs i β → groundListAgree T R f g q i)
    {n v : M} (hp : graphAt f n p) (hp' : graphAt g n p') (hv : graphAt R v q)
    (hle : groundHistoryLE T β v p) : groundHistoryLE T β v p' :=
  fun i hi => h i hi n p p' v hp hp' hv (hle i hi)

variable [M ⊨ ZFC.theory]

theorem groundTwins.step (h : groundTwins L R f g q β)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hf : functionGraph f w P) (hg : functionGraph g w P)
    (hi : belongs i β) (hiκ : belongs i κ)
    (ih : ∀ j, belongs j i → groundListAgree T R f g q j) :
    groundListAgree T R f g q i := by
  intro n p p' v hp hp' hv hcmp a x y' ha hx hy'
  have ff : functionOn f w := ⟨P,hf⟩
  have hn := ff.domain hp
  have hpP := hf.value hn hp
  have hpP' := hg.value hn hp'
  have hvP := (ho.2.1 _ _ hv).1
  obtain ⟨Y,hy,hxY⟩ := ((hh v).mp hvP).1.2 _ _ hx
  obtain ⟨t,ht',_⟩ := ht.1.entry hiκ
  apply (groundComparison.at_iff ht.1 ht').mpr
  by_cases he : isEmptySet y'
  · exact (ht.2 i t ht' a (ha.history ((hh v).mp hvP)) Y hy x hxY).2.1 y' he
  obtain ⟨y,hy0,_⟩ := ((hh p).mp hpP).1.1.entry hiκ
  obtain ⟨Q,S,b,F,hs'⟩ := hs.prefixStage ht hh hr hiκ
  obtain ⟨Z,hZ,_⟩ := hl.1.entry hiκ
  obtain ⟨hl',hreg⟩ := hl.layer ht hs.alphabet hs' hZ hy ht'
  obtain ⟨A,hA,hA'⟩ := hreg x hxY y (((hh p).mp hpP).1.letter hs.alphabet.1 hy hy0)
  obtain ⟨A',hA2,hA2'⟩ := hreg x hxY y' (((hh p').mp hpP').1.letter hs.alphabet.1 hy hy')
  have hva := (hs'.restrict.at_iff hh hvP a).mpr ha
  have haQ := hs'.proj.graph.value hvP hva
  have haa := (hA' a haQ).mpr ((groundComparison.at_iff ht.1 ht').mp (hcmp a x y ha hx hy0))
  apply (hA2' a haQ).mp
  apply (hA2.2 a).mpr
  refine ⟨haQ,fun c hca => ?_⟩
  obtain ⟨r,hrv,hrc⟩ := hs'.proj.lift hva hca
  have hrq := ho.2.2 _ _ _ hrv hv
  obtain ⟨m,d,d',k,hmd,hmd',⟨s,hsr,hsd⟩,hkd,hkd'⟩ :=
    h n p p' hp hp' i hi ⟨y',hy',he⟩ r hrq
  have hsP := (ho.2.1 _ _ hsr).1
  obtain ⟨u,hu,hsu,_⟩ := hs'.proj.graph.2 s hsP
  have huc := hs'.proj.mono hsu hrc hsr
  have huA := hA.1.2 _ _ huc (hA.1.2 _ _ hca haa)
  have hsd0 : groundHistoryLE T i s d := fun j hj =>
    ((hr.at_iff s d).mp hsd).2.2 j (hs.second.cardinal.1.1 _ hiκ _ hj)
  have hsd1 := ground_agree_cut ih hmd hmd' (ho.2.2 _ _ _ hsr hrq) hsd0
  have hm := ff.domain hmd
  have hd := hkd.read hl ht hs.alphabet hh hs' hZ hy ht' hpP (hf.value hm hmd) hy0 hsu hsd0
  have hd' := hkd'.read hl ht hs.alphabet hh hs' hZ hy ht' hpP' (hg.value hm hmd') hy' hsu hsd1
  exact ⟨u,huc,(hA2' u hu).mpr ((hl'.same hd hd' hxY).mp ((hA' u hu).mp huA))⟩

theorem groundTwins.matching (h : groundTwins L R f g q β)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hf : functionGraph f w P) (hg : functionGraph g w P)
    (hβ : belongs β κ) :
    ∀ n p p' v, graphAt f n p → graphAt g n p' → graphAt R v q →
      groundHistoryLE T β v p → groundHistoryLE T β v p' := by
  have hall : ∀ i, belongs i β → groundListAgree T R f g q i := by
    intro i hi
    by_contra hn
    obtain ⟨D,hD⟩ := ground_separate β (notQ (groundListAgreeF 0 1 2 3 4 5)) ![T,R,f,g,q]
    have hd (j : M) : belongs j D ↔ belongs j β ∧ ¬groundListAgree T R f g q j := by
      simp only [hD,notQ,BoundedFormula.realize_not,realize_groundListAgree]
      rfl
    obtain ⟨j,hj,hmin⟩ := ground_minimal (show ∃ j, belongs j D from ⟨i,(hd i).mpr ⟨hi,hn⟩⟩)
    obtain ⟨hjβ,hbad⟩ := (hd j).mp hj
    apply hbad
    apply h.step hs ht hh hr ho hl hf hg hjβ (hs.second.cardinal.1.1 _ hβ _ hjβ)
    intro l hl'
    by_contra hb
    exact hmin _ hl' ((hd _).mpr ⟨hs.second.cardinal.1.2 _ hβ _ hjβ _ hl',hb⟩)
  exact fun _ _ _ _ hp hp' hv => ground_agree_cut hall hp hp' hv

end Michael.Internal
