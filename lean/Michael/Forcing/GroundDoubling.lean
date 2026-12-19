module

public import Michael.Forcing.GroundNatural
public import Michael.Forcing.GroundRecursion
public import Michael.Forcing.GroundEmbeddings

/-!
# An internal doubling function

The graph constructed here belongs to the ground model, including when
its natural numbers are externally nonstandard.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundDoubleStep (i g y : M) : Prop :=
  (isEmptySet i ∧ isEmptySet y) ∨
    ∃ j a b, isSuccessor j i ∧ graphAt g j a ∧ isSuccessor a b ∧ isSuccessor b y

def groundDoubleStepF (i g y : Fin n) : Code n :=
  let j := (Fin.last n).castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc
  let b := Fin.last (n+2)
  (isEmptySetF i ⊓ isEmptySetF y) ⊔ exQ (exQ (exQ
    (isSuccessorF j i.castSucc.castSucc.castSucc ⊓
      (graphAtF g.castSucc.castSucc.castSucc j a ⊓
        (isSuccessorF a b ⊓ isSuccessorF b y.castSucc.castSucc.castSucc)))))

theorem realize_groundDoubleStep (i g y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDoubleStepF i g y).Realize a v ↔ groundDoubleStep (v i) (v g) (v y) := by
  simp only [groundDoubleStepF,groundDoubleStep,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_isEmptySet,
    realize_isSuccessor,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundDoubling (w d : M) : Prop :=
  functionGraph d w w ∧ ∀ i y, graphAt d i y → groundDoubleStep i d y

variable [M ⊨ ZFC.theory] {w i j g d x y z : M}

theorem groundDoubleStep.zero (h : groundDoubleStep i g y) (he : isEmptySet i) :
    isEmptySet y := by
  rcases h with ⟨_,hy⟩ | ⟨j,_,_,hj,_,_,_⟩
  · exact hy
  · exact (he j ((hj j).mpr (.inr rfl))).elim

theorem groundDoubleStep.successor (hw : omegaSet w) (hi : belongs i w)
    (hs : isSuccessor j i) (h : groundDoubleStep i g y) :
    ∃ a b, graphAt g j a ∧ isSuccessor a b ∧ isSuccessor b y := by
  rcases h with ⟨he,_⟩ | ⟨k,a,b,hk,ha,hb,hy⟩
  · exact (he j ((hs j).mpr (.inr rfl))).elim
  · have hjw := hw.transitive i hi j ((hs j).mpr (.inr rfl))
    have hkw := hw.transitive i hi k ((hk k).mpr (.inr rfl))
    obtain rfl := hs.injective (hw.member_ordinal hjw) (hw.member_ordinal hkw) hk
    exact ⟨a,b,ha,hb,hy⟩

theorem ground_doubling (hw : omegaSet w) : ∃ d, groundDoubling w d := by
  let φ : Code 4 := groundDoubleStepF 1 2 3
  have realize (i g y : M) : groundStep φ ![w] i g y ↔ groundDoubleStep i g y := by
    exact realize_groundDoubleStep _ _ _ _ _
  have step : ∀ i, belongs i w → ∀ g, functionGraph g i w →
      ∃! y, belongs y w ∧ groundStep φ ![w] i g y := by
    intro i hi g hg
    simp only [realize]
    rcases hw.zero_or_successor hi with he | ⟨j,hjw,hji⟩
    · obtain ⟨e,hew,he'⟩ := hw.1.1
      refine ⟨e,⟨hew,.inl ⟨he,he'⟩⟩,?_⟩
      intro y hy
      exact (hy.2.zero he).unique he'
    · have hji' := (hji j).mpr (.inr rfl)
      obtain ⟨a,haw,ha,hu⟩ := hg.2 j hji'
      obtain ⟨b,hbw,hb⟩ := hw.1.2 a haw
      obtain ⟨y,hyw,hy⟩ := hw.1.2 b hbw
      refine ⟨y,⟨hyw,.inr ⟨j,a,b,hji,ha,hb,hy⟩⟩,?_⟩
      intro z hz
      obtain ⟨a',b',ha',hb',hy'⟩ := hz.2.successor hw hi hji
      obtain rfl := hu a' ha'
      obtain rfl := hb'.unique hb
      exact hy'.unique hy
  obtain ⟨d,hd,_⟩ := ground_bounded_recursion w w hw.transitive φ ![w] step
  refine ⟨d,hd.1,?_⟩
  intro i y hy
  obtain ⟨g,hg,hgd,hs⟩ := hd.2 i y hy
  rcases (realize _ _ _).mp hs with he | ⟨j,a,b,hj,ha,hb,hy⟩
  · exact .inl he
  · obtain ⟨p,hp,hpair⟩ := ha
    exact .inr ⟨j,a,b,hj,⟨p,hgd p hp,hpair⟩,hb,hy⟩

theorem groundDoubling.successor (hw : omegaSet w) (hd : groundDoubling w d)
    (hi : belongs i w) (hs : isSuccessor j i) (hx : graphAt d j x)
    (hy : graphAt d i y) : ∃ b, isSuccessor x b ∧ isSuccessor b y := by
  obtain ⟨a,b,ha,hb,hby⟩ := (hd.2 i y hy).successor hw hi hs
  have hjw := hw.transitive i hi j ((hs j).mpr (.inr rfl))
  obtain rfl := hd.1.single hjw ha hx
  exact ⟨b,hb,hby⟩

def groundDoubleSeparated (d i : M) : Prop :=
  ∀ j x y z, belongs j i → graphAt d j x → graphAt d i y →
    isSuccessor x z → belongs z y

def groundDoubleSeparatedF (d i : Fin n) : Code n :=
  let j := (Fin.last n).castSucc.castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc.castSucc
  let y := (Fin.last (n+2)).castSucc
  let z := Fin.last (n+3)
  let d' := d.castSucc.castSucc.castSucc.castSucc
  let i' := i.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (allQ (allQ (impQ
    (belongsF j i' ⊓ (graphAtF d' j x ⊓ (graphAtF d' i' y ⊓ isSuccessorF x z)))
    (belongsF z y)))))

theorem realize_groundDoubleSeparated (d i : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDoubleSeparatedF d i).Realize a v ↔ groundDoubleSeparated (v d) (v i) := by
  simp only [groundDoubleSeparatedF,groundDoubleSeparated,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_isSuccessor,Fin.snoc_last,Fin.snoc_castSucc,
    and_imp]

theorem groundDoubling.separated (hw : omegaSet w) (hd : groundDoubling w d)
    (hi : belongs i w) : groundDoubleSeparated d i := by
  have h := ground_omega_induction hw (groundDoubleSeparatedF 0 1) ![d]
  simp only [realize_groundDoubleSeparated] at h
  apply h _ _ i hi
  · intro i he j _ _ _ hj
    exact (he j hj).elim
  · intro i hi ih k hk j x y z hj hx hy hz
    obtain ⟨a,haw,ha,_⟩ := hd.1.2 i hi
    obtain ⟨k',hkw,hk'⟩ := hw.1.2 i hi
    have hkwe : belongs k w := (hk'.unique hk) ▸ hkw
    obtain ⟨b,hb,hby⟩ := hd.successor hw hkwe hk ha hy
    rcases (hk j).mp hj with hj | rfl
    · exact (hby z).mpr (.inl ((hb z).mpr (.inl (ih j x a z hj hx ha hz))))
    · obtain rfl := hd.1.single hi hx ha
      obtain rfl := hz.unique hb
      exact (hby _).mpr (.inr rfl)

theorem groundDoubling.strictMono (hw : omegaSet w) (hd : groundDoubling w d)
    (hi : belongs i w) (hji : belongs j i) (hx : graphAt d j x)
    (hy : graphAt d i y) : belongs x y := by
  obtain ⟨z,hz⟩ := ground_successor x
  have hzy := hd.separated hw hi j x y z hji hx hy hz
  exact (hw.member_ordinal (hd.1.value hi hy)).1 z hzy x ((hz x).mpr (.inr rfl))

theorem groundDoubling.injective (hw : omegaSet w) (hd : groundDoubling w d) :
    injectiveGraph d w w := by
  refine ⟨hd.1,?_⟩
  rintro i j y ⟨hi,hj⟩
  have domain (k a : M) (h : graphAt d k a) : belongs k w := by
    obtain ⟨p,hp,hpair⟩ := h
    obtain ⟨k',hk,_,_,he⟩ := hd.1.1 p hp
    exact (hpair.inj he).1.symm ▸ hk
  have hiw := domain _ _ hi
  have hjw := domain _ _ hj
  rcases ground_ordinal_compare (hw.member_ordinal hiw) (hw.member_ordinal hjw) with h | h | h
  · exact (ground_not_self y (hd.strictMono hw hjw h hi hj)).elim
  · exact h
  · exact (ground_not_self y (hd.strictMono hw hiw h hj hi)).elim

theorem groundDoubling.even_ne_odd (hw : omegaSet w) (hd : groundDoubling w d)
    (hi : belongs i w) (hj : belongs j w) (hx : graphAt d i x)
    (hy : graphAt d j y) (hz : isSuccessor y z) : x ≠ z := by
  intro he
  subst z
  rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal hj) with h | rfl | h
  · have hxy := hd.strictMono hw hj h hx hy
    have hyx := (hz y).mpr (.inr rfl)
    exact ground_not_self y ((hw.member_ordinal (hd.1.value hj hy)).1 x hxy y hyx)
  · obtain rfl := hd.1.single hi hx hy
    exact ground_not_self _ ((hz _).mpr (.inr rfl))
  · exact ground_not_self x (hd.separated hw hi j y x x h hy hx hz)

end Michael.Internal
