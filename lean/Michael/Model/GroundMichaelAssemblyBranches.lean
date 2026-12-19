module

public import Michael.Model.GroundMichaelAssemblySlalom

/-! # The bound for new branches across two arbitrary presentations

Only the tree is required to agree. The real providing the bound is
allowed to belong to an intermediate extension, not to the ground.
-/
@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M N D : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  [language.Structure N] [N ⊨ ZFC.theory] [language.Structure D] [D ⊨ ZFC.theory]

variable {e : M → N} {a : M → D} {w U m s : M} {T K Y C z : N} {V B E x v : D}

def groundCheckedTrace (e : M → N) (a : M → D) (U : M) (T : N) (V : D) : Prop :=
  isSubset T (e U) ∧ isSubset V (a U) ∧
  ∀ i, belongs i U → (belongs (e i) T ↔ belongs (a i) V)

def groundCheckedLists (e : M → N) (a : M → D) (w : M) (Y : N) (x : D) : Prop :=
  ∀ i, belongs i w → ∃ u, functionGraph u i w ∧ isSubset (a u) x ∧
    ∃ A, graphAt Y (e i) A ∧ belongs (e u) A

theorem groundCheckedTrace.finiteLevels (h : groundCheckedTrace e a U T V)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w)
    (hfin : groundFiniteLevels T (e w)) : groundFiniteLevels V (a w) := by
  intro m hm
  obtain ⟨m,hm0,rfl⟩ := (k.members m w).mp hm
  obtain ⟨D,hD,hDf⟩ := hfin (e m) ((c.mem m w).mpr hm0)
  have hDA : isSubset D (e U) := fun x hx => h.1 x ((hD x).mp hx).1
  obtain ⟨D0,rfl,hD0f,hD0A⟩ := c.oldFin hDf hDA
  refine ⟨a D0,?_,k.pushFin hD0f⟩
  intro s
  constructor
  · intro hsD
    obtain ⟨s0,hs0,rfl⟩ := (k.members s D0).mp hsD
    obtain ⟨hsX,hsf⟩ := (hD (e s0)).mp ((c.mem s0 D0).mpr hs0)
    exact ⟨(h.2.2 s0 (hD0A s0 hs0)).mp hsX,
      k.push_function (c.pull_function hsf)⟩
  · rintro ⟨hsY,hsf⟩
    obtain ⟨s0,hs0A,rfl⟩ := (k.members s U).mp (h.2.1 s hsY)
    apply (k.mem s0 D0).mpr
    apply (c.mem s0 D0).mp
    exact (hD (e s0)).mpr
      ⟨(h.2.2 s0 hs0A).mpr hsY,c.push_function (k.pull_function hsf)⟩

theorem groundCheckedLists.through_prefix (hcap : groundCheckedLists e a w Y x)
    (c : GroundTailCheck e w) (k0 : GroundTailCheck a w)
    (hw : omegaSet w) (hC : baireSpace C (e w))
    (hB : baireSpace B (a w))
    (hK : groundBranches K C (e w) T)
    (ht : groundCanonicalTree (e U) K T)
    (htrace : groundCheckedTrace e a U T V)
    (hE : groundBranches E B (a w) V)
    (hfin : groundFiniteLevels T (e w)) (hx : belongs x E)
    (hm : belongs m w) (hs' : functionGraph s m w) (hsx : isSubset (a s) x) :
    ∃ f, belongs f K ∧ isSubset (e s) f ∧
      ∀ i, belongs i (e w) → groundListAdmits (e w) Y f i := by
  apply hK.realize_lists c.omega hC hfin ((c.mem m w).mpr hm)
    (c.push_function hs')
  intro k hk
  obtain ⟨k,hk0,rfl⟩ := (c.members k w).mp hk
  have up : ∃ l, belongs l w ∧ isSubset m l ∧ isSubset k l := by
    rcases ground_ordinal_compare (hw.member_ordinal hm) (hw.member_ordinal hk0) with h | rfl | h
    · exact ⟨k,hk0,(hw.member_ordinal hk0).1 _ h,fun _ v => v⟩
    · exact ⟨m,hm,fun _ v => v,fun _ v => v⟩
    · exact ⟨m,hm,fun _ v => v,(hw.member_ordinal hm).1 _ h⟩
  obtain ⟨l,hl,hml,hkl⟩ := up
  obtain ⟨u,hu,hu',hux⟩ := ((hE x).mp hx).2 _ ((k0.mem l w).mpr hl)
  obtain ⟨u,hu0,rfl⟩ := (k0.members u U).mp (htrace.2.1 u hu)
  obtain ⟨_,g,hgK,hug⟩ := (ht _).mp ((htrace.2.2 u hu0).mpr hu)
  have hx' : functionOn x (a w) := ⟨_,(hB x).mp ((hE x).mp hx).1⟩
  have hr : groundRestriction (a u) x (a l) := ⟨⟨_,hu'⟩,hux⟩
  have sub (i b : M) (hi : isSubset i l) (hb : functionGraph b i w)
      (hbx : isSubset (a b) x) : isSubset (e b) g := by
    have hr' : groundRestriction (a b) x (a i) :=
      ⟨⟨_,k0.push_function hb⟩,hbx⟩
    have hbu := (k0.subset b u).mp (hr'.nested hr hx'
      ((k0.subset i l).mpr hi)).2
    exact fun _ h => hug _ ((c.subset b u).mpr hbu _ h)
  refine ⟨g,hgK,sub m s hml hs' hsx,?_⟩
  intro i hi
  obtain ⟨i,hik,rfl⟩ := (c.members i k).mp hi
  obtain ⟨b,hb,hbx,A,hA,hbA⟩ := hcap i (hw.transitive k hk0 i hik)
  exact ⟨A,e b,hA,hbA,c.push_function hb,
    sub _ _ ((hw.member_ordinal hl).1 i (hkl i hik)) hb hbx⟩

theorem groundCheckedLists.bound (hcap : groundCheckedLists e a w Y x)
    (c : GroundTailCheck e w) (k0 : GroundTailCheck a w)
    (hw : omegaSet w) (hC : baireSpace C (e w))
    (hB : baireSpace B (a w))
    (hK : groundBranches K C (e w) T)
    (ht : groundCanonicalTree (e U) K T)
    (htrace : groundCheckedTrace e a U T V)
    (hE : groundBranches E B (a w) V)
    (hfin : groundFiniteLevels T (e w)) (hx : belongs x E)
    (hh : functionGraph v (a w) (a w))
    (htr : ∀ i, belongs i w → ∀ j, belongs j w →
      (graphAt z (e i) (e j) ↔ graphAt v (a i) (a j)))
    (hold : ∀ f, belongs f K →
      (∀ i, belongs i (e w) → groundListAdmits (e w) Y f i) →
      ∀ i, belongs i (e w) → groundLabelBelow f i z i) :
    ∀ i, belongs i (a w) → groundLabelBelow x i v i := by
  intro i hi p q hxp hhq
  obtain ⟨i,hi0,rfl⟩ := (k0.members i w).mp hi
  obtain ⟨m,hm,hstep⟩ := hw.1.2 i hi0
  have him := (hstep i).mpr (.inr rfl)
  obtain ⟨s,hs',hsx,_⟩ := hcap m hm
  obtain ⟨f,hf,hsf,hall⟩ := hcap.through_prefix c k0 hw hC hB hK ht htrace hE hfin hx hm hs' hsx
  obtain ⟨p',_,hsp,_⟩ := hs'.2 i him
  obtain ⟨q',hq',rfl⟩ := (k0.members _ _).mp (hh.value hi hhq)
  obtain rfl := ((hB x).mp ((hE x).mp hx).1).single hi hxp
    (((k0.graph_iff s i p').mpr hsp).mono hsx)
  exact (k0.subset p' q').mpr ((c.subset p' q').mp
    (hold f hf hall _ ((c.mem i w).mpr hi0) _ _
      (((c.graph_iff s i p').mpr hsp).mono hsf) ((htr i hi0 q' hq').mpr hhq)))

end Michael.Internal
