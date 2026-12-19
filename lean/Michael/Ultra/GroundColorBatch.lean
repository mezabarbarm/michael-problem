module

public import Michael.Ultra.GroundColorLimit

/-!
# Combining countably many thin families

At coordinate i with budget a, families indexed outside a have the
same color b. The family indexed by zero reserves room for b. The
others with index in a use at most a colors each.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w h v c D g f k F i a b X : M}

def groundColorOccurs (c D i b : M) : Prop :=
  ∃ e, belongs e D ∧ ∃ x, graphAt c e x ∧ graphAt x i b

def groundColorOccursF (c D i b : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) D.castSucc ⊓
    exQ (graphAtF c.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
      graphAtF (Fin.last (n+1)) i.castSucc.castSucc b.castSucc.castSucc))

theorem realize_groundColorOccurs (c D i b : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorOccursF c D i b).Realize e z ↔ groundColorOccurs (z c) (z D) (z i) (z b) := by
  simp only [groundColorOccursF,groundColorOccurs,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorRoom (c D i a b X : M) : Prop :=
  embeds X a ∧ belongs b X ∧ ∀ d, groundColorOccurs c D i d → belongs d X

def groundColorRoomF (c D i a b X : Fin n) : Code n :=
  embedsF X a ⊓ (belongsF b X ⊓ allQ
    (impQ (groundColorOccursF c.castSucc D.castSucc i.castSucc (Fin.last n))
      (belongsF (Fin.last n) X.castSucc)))

theorem realize_groundColorRoom (c D i a b X : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorRoomF c D i a b X).Realize e z ↔
      groundColorRoom (z c) (z D) (z i) (z a) (z b) (z X) := by
  simp only [groundColorRoomF,groundColorRoom,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_embeds,
    realize_groundColorOccurs,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorNarrow (c D f v : M) : Prop :=
  ∀ i a b, graphAt f i a → graphAt v i b → ∃ X, groundColorRoom c D i a b X

def groundColorNarrowF (c D f v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (x : Fin m) => x.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (x : Fin m) => (l3 x).castSucc
  allQ (allQ (allQ (impQ (graphAtF (l3 f) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc) (impQ (graphAtF (l3 v) (Fin.last n).castSucc.castSucc
      (Fin.last (n+2))) (exQ (groundColorRoomF (l4 c) (l4 D) (l3 (Fin.last n))
        (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3))))))))

theorem realize_groundColorNarrow (c D f v : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorNarrowF c D f v).Realize e z ↔
      groundColorNarrow (z c) (z D) (z f) (z v) := by
  simp only [groundColorNarrowF,groundColorNarrow,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,realize_graphAt,
    realize_groundColorRoom,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorSlice (c D i a b k X : M) : Prop :=
  embeds X a ∧ (isEmptySet k → belongs b X) ∧
    ∀ d, groundColorOccurs c D i d → belongs d X ∧ (¬belongs k a → d = b)

def groundColorSliceF (c D i a b k X : Fin n) : Code n :=
  embedsF X a ⊓ (impQ (isEmptySetF k) (belongsF b X) ⊓ allQ
    (impQ (groundColorOccursF c.castSucc D.castSucc i.castSucc (Fin.last n))
      (belongsF (Fin.last n) X.castSucc ⊓ impQ (notQ (belongsF k.castSucc a.castSucc))
        (sameF (Fin.last n) b.castSucc))))

theorem realize_groundColorSlice (c D i a b k X : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorSliceF c D i a b k X).Realize e z ↔
      groundColorSlice (z c) (z D) (z i) (z a) (z b) (z k) (z X) := by
  simp only [groundColorSliceF,groundColorSlice,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,BoundedFormula.realize_not,
    realize_belongs,realize_embeds,realize_isEmptySet,realize_same,
    realize_groundColorOccurs,Fin.snoc_last,Fin.snoc_castSucc]

def groundColorBatch (c D g v k : M) : Prop :=
  ∀ i a b, graphAt g i a → graphAt v i b → ∃ X, groundColorSlice c D i a b k X

def groundColorBatchF (c D g v k : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (x : Fin m) => x.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (x : Fin m) => (l3 x).castSucc
  allQ (allQ (allQ (impQ (graphAtF (l3 g) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc) (impQ (graphAtF (l3 v) (Fin.last n).castSucc.castSucc
      (Fin.last (n+2))) (exQ (groundColorSliceF (l4 c) (l4 D) (l3 (Fin.last n))
        (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (l4 k)
        (Fin.last (n+3))))))))

theorem realize_groundColorBatch (c D g v k : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorBatchF c D g v k).Realize e z ↔
      groundColorBatch (z c) (z D) (z g) (z v) (z k) := by
  simp only [groundColorBatchF,groundColorBatch,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,realize_graphAt,
    realize_groundColorSlice,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem singletonSet.embed_nonempty (h : singletonSet X b) (ha : ¬isEmptySet a) :
    embeds X a := by
  unfold isEmptySet at ha
  push Not at ha
  obtain ⟨y,hy⟩ := ha
  apply ground_injection X a (sameF 0 2) ![y] (fun _ z => y = z)
    (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨y,rfl,fun _ h => h.symm⟩)
    (fun _ _ _ h => h ▸ hy)
  exact fun x hx z hz _ _ _ => ((h x).mp hx).trans ((h z).mp hz).symm

theorem groundColorBatch.empty (hd : isEmptySet D) (hg : groundWidth w g) (c v k : M) :
    groundColorBatch c D g v k := by
  intro i a b hia _
  obtain ⟨X,hx⟩ := doubleton_exists b b
  exact ⟨X,(singleton_iff.mpr hx).embed_nonempty (hg.2.1 i a hia),
    fun _ => (hx b).mpr (.inl rfl),fun _ ⟨e,he,_⟩ => (hd e he).elim⟩

theorem functionOn.union_range {A : M} (hf : functionOn F A) :
    ∃ D, ∀ x, belongs x D ↔ ∃ k X, graphAt F k X ∧ belongs x X := by
  obtain ⟨V,hV,_⟩ := hf.range
  obtain ⟨D,hD⟩ := ground_union V
  refine ⟨D,fun x => (hD x).trans ⟨?_,?_⟩⟩
  · rintro ⟨X,hX,hx⟩
    obtain ⟨k,hk⟩ := (hV X).mp hX
    exact ⟨k,X,hk,hx⟩
  · rintro ⟨k,X,hk,hx⟩
    exact ⟨X,(hV X).mpr ⟨k,hk⟩,hx⟩

theorem groundColorBatch.merge (hw : omegaSet w) (hf : groundWidth w f)
    (hg : groundWidth w g) (hsq : ∀ i m a, graphAt f i m → graphAt g i a →
      ∀ W, groundProduct W a a → embeds W m)
    (hF : functionOn F w) (hbatch : ∀ k E, graphAt F k E → groundColorBatch c E g v k)
    (hD : ∀ x, belongs x D → ∃ k E, graphAt F k E ∧ belongs x E) :
    groundColorNarrow c D f v := by
  intro i m b him hib
  have hi := (show functionOn f w from ⟨w,hf.1⟩).domain him
  obtain ⟨a,ha,hia,_⟩ := hg.1.2 i hi
  let φ : Code 7 := exQ (graphAtF 0 5 7 ⊓ groundColorSliceF 1 7 2 3 4 5 6)
  obtain ⟨G,hG,hG'⟩ := ground_uniformize a φ ![F,c,i,a,b] (by
    intro k hk
    obtain ⟨E,he,_⟩ := hF.entry (hw.transitive a ha k hk)
    obtain ⟨X,hx⟩ := hbatch k E he i a b hia hib
    refine ⟨X,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundColorSlice]
    exact ⟨E,he,hx⟩)
  have hs (k X : M) (hk : graphAt G k X) :
      ∃ E, graphAt F k E ∧ groundColorSlice c E i a b k X := by
    have h := hG' k X hk
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundColorSlice] at h
    exact h
  obtain ⟨Y,hY⟩ := hG.union_range
  obtain ⟨W,hW,_⟩ := ground_product a a
  have hYm : embeds Y m := by
    refine (embeds_indexed_union_product hW (embeds.refl a) hG ?_ ?_).trans
      (hsq i m a him hia W hW)
    · intro k _ X hk
      obtain ⟨_,_,hx⟩ := hs k X hk
      exact hx.1
    · intro x hx
      obtain ⟨k,X,hk,hx⟩ := (hY x).mp hx
      exact ⟨k,hG.domain hk,X,hk,hx⟩
  have hb : belongs b Y := by
    obtain ⟨o,ho,ho'⟩ := hw.1.1
    have hoa : belongs o a := by
      rcases ground_ordinal_compare (hw.member_ordinal ho) (hw.member_ordinal ha)
        with h|rfl|h
      · exact h
      · exact (hg.2.1 i o hia ho').elim
      · exact (ho' _ h).elim
    obtain ⟨X,hx,_⟩ := hG.entry hoa
    obtain ⟨_,_,ht⟩ := hs o X hx
    exact (hY b).mpr ⟨o,X,hx,ht.2.1 ho'⟩
  refine ⟨Y,hYm,hb,?_⟩
  rintro d ⟨e,he,x,hx,hd⟩
  obtain ⟨k,E,hk,he⟩ := hD e he
  have hocc : groundColorOccurs c E i d := ⟨e,he,x,hx,hd⟩
  by_cases hka : belongs k a
  · obtain ⟨X,hX,_⟩ := hG.entry hka
    obtain ⟨E',hk',ht⟩ := hs k X hX
    obtain rfl := hF.single hk hk'
    exact (hY d).mpr ⟨k,X,hX,(ht.2.2 d hocc).1⟩
  · obtain ⟨X,ht⟩ := hbatch k E hk i a b hia hib
    exact ((ht.2.2 d hocc).2 hka).symm ▸ hb

end Michael.Internal
