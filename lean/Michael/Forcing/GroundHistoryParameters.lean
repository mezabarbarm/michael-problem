module

public import Michael.Forcing.GroundSimultaneous
public import Michael.Forcing.GroundHistorySuccessor

/-!
# One parameter set for all cuts of an internal iteration

The carrier contains the cuts, histories, subsets of each stage and
binary relations between histories of any two stages.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w κ K D V A i j P R S L π U : M}

def groundLayer (T C w i P R : M) : Prop :=
  groundHistories P i C w ∧ groundHistoryOrder R P T i

def groundLayerF (T C w i P R : Fin n) : Code n :=
  groundHistoriesF P i C w ⊓ groundHistoryOrderF R P T i

theorem realize_groundLayer (T C w i P R : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLayerF T C w i P R).Realize a v ↔
      groundLayer (v T) (v C) (v w) (v i) (v P) (v R) := by
  simp only [groundLayerF,groundLayer,BoundedFormula.realize_inf,realize_groundHistories,
    realize_groundHistoryOrder]

def groundLayerAdvance (T C w i U : M) : Prop :=
  ∀ j, isSuccessor i j → ∀ P R, groundLayer T C w i P R →
    ∀ S L, groundLayer T C w j S L →
      ∀ π, groundHistoryProjection π S P i → groundMasterAdvance P R S L π U

def groundLayerAdvanceF (T C w i U : Fin n) : Code n :=
  let j := Fin.last n
  let P := (Fin.last (n+1)).castSucc
  let R := Fin.last (n+2)
  let S := (Fin.last (n+3)).castSucc
  let L := Fin.last (n+4)
  let π := Fin.last (n+5)
  let f := fun k : Fin n => k.castSucc.castSucc.castSucc
  let g := fun k : Fin n => (f k).castSucc.castSucc
  allQ (impQ (isSuccessorF i.castSucc j) (allQ (allQ
    (impQ (groundLayerF (f T) (f C) (f w) (f i) P R)
      (allQ (allQ (impQ (groundLayerF (g T) (g C) (g w)
        j.castSucc.castSucc.castSucc.castSucc S L)
        (allQ (impQ (groundHistoryProjectionF π S.castSucc P.castSucc.castSucc.castSucc (g i).castSucc)
          (groundMasterAdvanceF P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
            S.castSucc L.castSucc π (g U).castSucc))))))))))

theorem realize_groundLayerAdvance (T C w i U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLayerAdvanceF T C w i U).Realize a v ↔
      groundLayerAdvance (v T) (v C) (v w) (v i) (v U) := by
  simp only [groundLayerAdvanceF,groundLayerAdvance,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_isSuccessor,realize_groundLayer,
    realize_groundHistoryProjection,realize_groundMasterAdvance,Fin.snoc_last,Fin.snoc_castSucc]

structure groundHistoryParameters (κ C w D V A : M) : Prop where
  cuts : isSuccessor κ D
  stages : ∀ p, belongs p V ↔ ∃ i, belongs i D ∧ groundHistory p i C w
  cut : isSubset D A
  point : isSubset V A
  sets : ∀ X, isSubset X V → belongs X A
  relations : ∀ F, (∀ z, belongs z F →
    ∃ p, belongs p V ∧ ∃ q, belongs q V ∧ pairCode z p q) → belongs F A

variable [M ⊨ ZFC.theory]

theorem groundLayer.unique (hp : groundLayer T C w i P R) (hs : groundLayer T C w i S L) :
    P = S ∧ R = L := by
  obtain rfl : P = S := extensionality fun x => (hp.1 x).trans (hs.1 x).symm
  exact ⟨rfl,extensionality fun x => (hp.2 x).trans (hs.2 x).symm⟩

theorem ground_history_parameters (hc : groundAlphabet κ K C) (hκ : ordinalSet κ) (w : M) :
    ∃ D V A, groundHistoryParameters κ C w D V A := by
  obtain ⟨D,hd,H,hH,_⟩ := hc.levels hκ w
  obtain ⟨Y,hy,_⟩ := hH.1.range
  obtain ⟨V,hv⟩ := ground_union Y
  obtain ⟨E,he⟩ := ground_powerset V
  obtain ⟨Z,hz,_⟩ := ground_product V V
  obtain ⟨B,hb⟩ := ground_powerset Z
  obtain ⟨A₁,h₁⟩ := ground_union₂ D V
  obtain ⟨A₂,h₂⟩ := ground_union₂ E B
  obtain ⟨A,ha⟩ := ground_union₂ A₁ A₂
  refine ⟨D,V,A,hd,?_,fun _ h => (ha _).mpr (.inl ((h₁ _).mpr (.inl h))),
    fun _ h => (ha _).mpr (.inl ((h₁ _).mpr (.inr h))),
    fun _ h => (ha _).mpr (.inr ((h₂ _).mpr (.inl ((he _).mpr h)))),
    fun F h => (ha _).mpr (.inr ((h₂ _).mpr (.inr ((hb _).mpr
      (fun z e => (hz z).mpr (h _ e))))))⟩
  intro p
  rw [hv]
  constructor
  · rintro ⟨P,hp,hp'⟩
    obtain ⟨i,h⟩ := (hy P).mp hp
    exact ⟨i,hH.1.domain h,(hH.2 _ _ h p).mp hp'⟩
  · rintro ⟨i,hi,hp⟩
    obtain ⟨P,hP,_⟩ := hH.1.entry hi
    exact ⟨P,(hy P).mpr ⟨i,hP⟩,(hH.2 _ _ hP p).mpr hp⟩

namespace groundHistoryParameters
variable (h : groundHistoryParameters κ C w D V A)

include h
omit [M ⊨ ZFC.theory] in
theorem stage (hi : belongs i D) (hp : groundHistories P i C w) : isSubset P V :=
  fun p e => (h.stages p).mpr ⟨i,hi,(hp p).mp e⟩

omit [M ⊨ ZFC.theory] in
theorem parameters (hi : belongs i D) (hp : groundHistories P i C w) (R : M) :
    groundParameters P R A := by
  have hs := h.stage hi hp
  exact ⟨fun _ e => h.point _ (hs _ e),fun E e => h.sets E (fun _ a => hs _ (e.1 _ a))⟩

theorem successor (hκ : ordinalSet κ) (hi : belongs i κ) (hj : isSuccessor i j) :
    belongs j D := by
  apply (h.cuts j).mpr
  rcases ground_ordinal_compare (hj.ordinal (hκ.member hi)) hκ with e|e|e
  · exact .inl e
  · exact .inr e
  · rcases (hj _).mp e with e|e
    · exact (ground_not_self κ (hκ.1 i hi κ e)).elim
    · exact (ground_not_self κ (e.symm ▸ hi)).elim

end groundHistoryParameters
end Michael.Internal
