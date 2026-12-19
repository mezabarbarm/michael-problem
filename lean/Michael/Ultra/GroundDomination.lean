module

public import Michael.Ultra.GroundEntries
public import Michael.Ultra.GroundLengths

/-!
# Length and domination requirements on the actual row alphabet

The basic sets require length exceeding i and some member of the row
above g at every position in the row. For the filter construction the
function g can be arbitrary. A constant word witnesses a single finite
requirement. Pointwise maximum combines any two requirements.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w L i j g h t A B e U : M}

def groundUltraAbove (t g : M) : Prop :=
  ∀ k a b, graphAt g k a → graphAt t k b → isSubset a b

def groundUltraAboveF (t g : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let k := (Fin.last n).castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc
  let b := Fin.last (n+2)
  allQ (allQ (allQ (impQ (graphAtF (l g) k a)
    (impQ (graphAtF (l t) k b) (isSubsetF a b)))))

theorem realize_groundUltraAbove (t g : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraAboveF t g).Realize a v ↔ groundUltraAbove (v t) (v g) := by
  simp only [groundUltraAboveF,groundUltraAbove,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_isSubset,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraRequest (i g e : M) : Prop :=
  ∃ m A, pairCode e m A ∧ belongs i m ∧ ∃ t, belongs t A ∧ groundUltraAbove t g

def groundUltraRequestF (i g e : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let m := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  let t := Fin.last (n+2)
  exQ (exQ (pairCodeF (l e) m A ⊓ (belongsF (l i) m ⊓
    exQ (belongsF t A.castSucc ⊓ groundUltraAboveF t (l g).castSucc))))

theorem realize_groundUltraRequest (i g e : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraRequestF i g e).Realize a v ↔ groundUltraRequest (v i) (v g) (v e) := by
  simp only [groundUltraRequestF,groundUltraRequest,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_pairCode,realize_belongs,realize_groundUltraAbove,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraBasic (Ω i g A : M) : Prop :=
  ∀ e, belongs e A ↔ belongs e Ω ∧ groundUltraRequest i g e

def groundUltraBasicF (Ω i g A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) A.castSucc) (belongsF (Fin.last n) Ω.castSucc ⊓
    groundUltraRequestF i.castSucc g.castSucc (Fin.last n)))

theorem realize_groundUltraBasic (Ω i g A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraBasicF Ω i g A).Realize a v ↔ groundUltraBasic (v Ω) (v i) (v g) (v A) := by
  simp only [groundUltraBasicF,groundUltraBasic,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_belongs,
    realize_groundUltraRequest,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraDomination (Ω w U : M) : Prop :=
  ∀ i, belongs i w → ∀ g, functionGraph g w w → ∃ A, belongs A U ∧ groundUltraBasic Ω i g A

def groundUltraDominationF (Ω w U : Fin n) : Code n :=
  let i := (Fin.last n).castSucc.castSucc
  let g := Fin.last (n+1)
  let A := Fin.last (n+2)
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (allQ (impQ (functionGraphF g w.castSucc.castSucc w.castSucc.castSucc)
      (exQ (belongsF A U.castSucc.castSucc.castSucc ⊓
        groundUltraBasicF Ω.castSucc.castSucc.castSucc i g.castSucc A)))))

theorem realize_groundUltraDomination (Ω w U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraDominationF Ω w U).Realize a v ↔ groundUltraDomination (v Ω) (v w) (v U) := by
  simp only [groundUltraDominationF,groundUltraDomination,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,
    realize_groundUltraBasic,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_ultra_basic (Ω i g : M) : ∃! A, groundUltraBasic Ω i g A := by
  obtain ⟨A,ha⟩ := ground_separate Ω (groundUltraRequestF 0 1 2) ![i,g]
  simp only [realize_groundUltraRequest] at ha
  have h : groundUltraBasic Ω i g A := ha
  exact ⟨A,h,fun _ h' => extensionality fun e => (h' e).trans (h e).symm⟩

theorem groundUltraBasic.nonempty (h : groundUltraBasic Ω i g A)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hi : belongs i w) (hg : functionGraph g w w) : ∃ e, belongs e A := by
  obtain ⟨m,hm,hs⟩ := hw.1.2 i hi
  have him := (hs i).mpr (.inr rfl)
  obtain ⟨k,hk,hbd⟩ := groundFinite.values_bounded_on hw
    (groundFinite.omega_member hm) hg (hw.transitive m hm)
  obtain ⟨t,ht,he⟩ := ground_definable_function m w (sameF 2 0) ![k]
    (fun _ y => y = k) (fun _ _ => realize_same _ _ _ _)
    (fun _ _ => ⟨k,rfl,fun _ h => h⟩) (fun _ _ _ he => he.symm ▸ hk)
  have hd : functionOn t m := ⟨w,ht⟩
  have ht' {i a : M} (h : graphAt t i a) : a = k := (he _ (hd.domain h) _).mp h
  have hmono : groundUltraMono t := by
    intro _ _ x y _ hx hy
    rw [ht' hx,ht' hy]
    exact fun _ => id
  have hab : groundUltraAbove t g := by
    intro j a b ha hb
    rw [ht' hb]
    exact (hw.member_ordinal hk).1 a (hbd j a (hd.domain hb) ha)
  obtain ⟨D,hD⟩ := doubleton_exists t t
  obtain ⟨e,hp⟩ := pairCode_exists m D
  have hrow := groundUltraRow.singleton hw hm (fun h => h i him) ht hmono (singleton_iff.mpr hD)
  exact ⟨e,(h e).mpr ⟨(hΩ e).mpr ⟨m,D,hp,hrow⟩,m,D,hp,him,t,(hD t).mpr (.inl rfl),hab⟩⟩

private theorem pointwise_maximum (hw : omegaSet w)
    (hg : functionGraph g w w) (hh : functionGraph h w w) :
    ∃ f, functionGraph f w w ∧ groundUltraAbove f g ∧ groundUltraAbove f h := by
  let r := fun i m => ∃ a b, graphAt g i a ∧ graphAt h i b ∧
    ∀ z, belongs z m ↔ belongs z a ∨ belongs z b
  let φ : Code 4 := exQ (exQ (graphAtF 0 2 4 ⊓ (graphAtF 1 2 5 ⊓
    allQ (iffQ (belongsF 6 3) (belongsF 6 4 ⊔ belongsF 6 5)))))
  obtain ⟨f,hf,he⟩ := ground_definable_function w w φ ![g,h] r (by
    intro i m
    simp only [φ,exQ,allQ,iffQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_iff,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
      realize_belongs,realize_graphAt]
    rfl) (by
      intro i hi
      obtain ⟨a,_,ha,hu⟩ := hg.2 i hi
      obtain ⟨b,_,hb,hv⟩ := hh.2 i hi
      obtain ⟨m,hm⟩ := ground_union₂ a b
      refine ⟨m,⟨a,b,ha,hb,hm⟩,?_⟩
      rintro n ⟨a',b',ha',hb',hn⟩
      obtain rfl := hu _ ha'
      obtain rfl := hv _ hb'
      exact extensionality fun z => (hn z).trans (hm z).symm) (by
      rintro i hi m ⟨a,b,ha,hb,hm⟩
      have haw := hg.value hi ha
      have hbw := hh.value hi hb
      have hleft (h : isSubset a b) : m = b :=
        extensionality fun z => (hm z).trans ⟨fun hz => hz.elim (h z) id,Or.inr⟩
      rcases ground_ordinal_compare (hw.member_ordinal haw) (hw.member_ordinal hbw) with h|rfl|h
      · exact (hleft ((hw.member_ordinal hbw).1 a h)).symm ▸ hbw
      · exact (hleft (fun _ => id)).symm ▸ haw
      · have he : m = a := extensionality fun z => (hm z).trans
          ⟨fun hz => hz.elim id ((hw.member_ordinal haw).1 b h z),Or.inl⟩
        exact he.symm ▸ haw)
  have hd : functionOn f w := ⟨w,hf⟩
  refine ⟨f,hf,?_,?_⟩
  · intro i a m ha hm z hz
    have hi := hd.domain hm
    obtain ⟨_,_,ha',_,hz'⟩ := (he i hi m).mp hm
    exact (hz' z).mpr (.inl (hg.single hi ha ha' ▸ hz))
  · intro i b m hb hm z hz
    have hi := hd.domain hm
    obtain ⟨_,_,_,hb',hz'⟩ := (he i hi m).mp hm
    exact (hz' z).mpr (.inr (hh.single hi hb hb' ▸ hz))

theorem groundUltraBasic.anti (ha : groundUltraBasic Ω i g A) (hb : groundUltraBasic Ω j h B)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hij : belongs i j)
    (hh : functionGraph h w w) (hab : groundUltraAbove h g) : isSubset B A := by
  intro e he
  obtain ⟨heΩ,m,D,hpair,hjm,t,ht,ht'⟩ := (hb e).mp he
  obtain ⟨m',D',hp',hm,_,_,_,hrow⟩ := (hΩ e).mp heΩ
  obtain ⟨rfl,rfl⟩ := hpair.inj hp'
  refine (ha e).mpr ⟨heΩ,m,D,hpair,(hw.member_ordinal hm).1 j hjm i hij,t,ht,?_⟩
  intro k a b ha hb
  have hk := (show functionOn t m from ⟨w,(hrow t ht).1⟩).domain hb
  obtain ⟨c,_,hc,_⟩ := hh.2 k (hw.transitive m hm k hk)
  exact fun z hz => ht' k c b hc hb z (hab k a c ha hc z hz)

private theorem common_larger (hw : omegaSet w) (hi : belongs i w) (hj : belongs j w) :
    ∃ k, belongs k w ∧ belongs i k ∧ belongs j k := by
  obtain ⟨i',hi',hs⟩ := hw.1.2 i hi
  obtain ⟨k,hk,hik,hjk⟩ := hw.bound_step hi' hj
  exact ⟨k,hk,hik i ((hs i).mpr (.inr rfl)),hjk⟩

private theorem identity_graph (w : M) : ∃ g, functionGraph g w w := by
  obtain ⟨g,hg,_⟩ := ground_definable_function w w (sameF 0 1) (default : Fin 0 → M)
    Eq (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨_,rfl,fun _ he => he.symm⟩)
    (fun _ hx _ he => he ▸ hx)
  exact ⟨g,hg⟩

/-- The length-and-domination basis. This is only the initial set of
requirements for an ultrafilter with the full combinatorial properties. -/
theorem groundUltraEntries.domination_basis (hΩ : groundUltraEntries w Ω)
    (hw : omegaSet w) :
    ∃ B, groundFilterBasis Ω B ∧ groundUltraDomination Ω w B := by
  obtain ⟨Q,hq⟩ := ground_powerset Ω
  obtain ⟨B,hb⟩ := ground_separate Q
    (exQ (belongsF 3 1 ⊓ exQ (functionGraphF 4 1 1 ⊓ groundUltraBasicF 0 3 4 2))) ![Ω,w]
  have he (A : M) : belongs A B ↔
      ∃ i, belongs i w ∧ ∃ g, functionGraph g w w ∧ groundUltraBasic Ω i g A := by
    simp only [hb,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_functionGraph,realize_groundUltraBasic]
    refine ⟨And.right,fun ha => ⟨(hq A).mpr ?_,ha⟩⟩
    obtain ⟨_,_,_,_,h⟩ := ha
    exact fun e hx => ((h e).mp hx).1
  have hd : groundUltraDomination Ω w B := by
    intro i hi g hg
    obtain ⟨A,ha,_⟩ := ground_ultra_basic Ω i g
    exact ⟨A,(he A).mpr ⟨i,hi,g,hg,ha⟩,ha⟩
  obtain ⟨o,ho,_⟩ := hw.1.1
  obtain ⟨f,hf⟩ := identity_graph w
  obtain ⟨A,hA,_⟩ := hd o ho f hf
  refine ⟨B,⟨⟨A,hA⟩,?_,?_,?_⟩,hd⟩
  · exact fun D hD => (hq D).mp ((hb D).mp hD).1
  · intro D hD
    obtain ⟨i,hi,g,hg,h⟩ := (he D).mp hD
    exact h.nonempty hw hΩ hi hg
  · intro D E hD hE
    obtain ⟨i,hi,g,hg,h⟩ := (he D).mp hD
    obtain ⟨j,hj,k,hk,h'⟩ := (he E).mp hE
    obtain ⟨r,hr,hir,hjr⟩ := common_larger hw hi hj
    obtain ⟨l,hl,hgl,hkl⟩ := pointwise_maximum hw hg hk
    obtain ⟨V,hV,hv⟩ := hd r hr l hl
    exact ⟨V,hV,h.anti hv hw hΩ hir hl hgl,h'.anti hv hw hΩ hjr hl hkl⟩

theorem groundUltraDomination.long (h : groundUltraDomination Ω w U)
    (hu : ultrafilterOn Ω U) (hl : groundUltraLengths w Ω L) : groundLong Ω w L U := by
  intro i hi
  obtain ⟨g,hg⟩ := identity_graph w
  obtain ⟨A,hA,ha⟩ := h i hi g hg
  obtain ⟨D,hd,_⟩ := ground_length_tail Ω L i
  refine ⟨D,hu.upward A D hA ?_ (fun e he => ((hd e).mp he).1),hd⟩
  intro e he
  obtain ⟨he,m,E,hp,him,_⟩ := (ha e).mp he
  exact (hd e).mpr ⟨he,m,(hl.2 e he m).mpr ⟨E,hp⟩,him⟩

theorem groundUltraEntries.dominating (hΩ : groundUltraEntries w Ω) (hw : omegaSet w)
    (hl : groundUltraLengths w Ω L) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U ∧ groundUltraDomination Ω w U := by
  obtain ⟨B,hb,h⟩ := hΩ.domination_basis hw
  obtain ⟨U,hu,hs⟩ := hb.extend
  have hd : groundUltraDomination Ω w U := by
    intro i hi g hg
    obtain ⟨A,hA,ha⟩ := h i hi g hg
    exact ⟨A,hs A hA,ha⟩
  have hlong := hd.long hu hl
  exact ⟨U,hlong.free hu hl.1,hlong,hd⟩

end Michael.Internal
