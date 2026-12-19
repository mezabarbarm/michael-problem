module

public import Michael.First.GroundInsertionLists
public import Michael.Forcing.GroundHistoryUnion

/-! # Transfer of a common bound to new branches

The two extensions only need to agree on the tree. The old slalom Y
can have arbitrary widths. A fixed Y and a fixed old h suffice: for
every length m, the same Y admits a single old point through the
desired m-prefix. The point, unlike Y and h, can depend on m.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t D J X w U m s h : M} {G H : Set M}

def GroundListTrace (hq : GroundGeneric D J H) (hs : forcingOrder D J X)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R t) (w : M)
    (Y : hq.Extension hs.preorder) (x : hg.Extension ho.preorder) : Prop :=
  ∀ i, belongs i w → ∃ u, functionGraph u i w ∧ isSubset (hg.embed ho u) x ∧
    ∃ A, graphAt Y (hq.embed hs i) A ∧ belongs (hq.embed hs u) A

namespace GroundListTrace

variable {hq : GroundGeneric D J H} {hs : forcingOrder D J X}
    {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
    {C K T Y : hq.Extension hs.preorder}
    {B E V x : hg.Extension ho.preorder}

theorem through_prefix (hcap : GroundListTrace hq hs hg ho w Y x)
    (hw : omegaSet w) (hC : baireSpace C (hq.embed hs w))
    (hB : baireSpace B (hg.embed ho w))
    (hK : groundBranches K C (hq.embed hs w) T)
    (ht : groundCanonicalTree (hq.embed hs U) K T)
    (htrace : GroundSetTrace hq hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hfin : groundFiniteLevels T (hq.embed hs w)) (hx : belongs x E)
    (hm : belongs m w) (hs' : functionGraph s m w) (hsx : isSubset (hg.embed ho s) x) :
    ∃ f, belongs f K ∧ isSubset (hq.embed hs s) f ∧
      ∀ i, belongs i (hq.embed hs w) → groundListAdmits (hq.embed hs w) Y f i := by
  let _ := hq.zfc hs
  let _ := hg.zfc ho
  apply hK.realize_lists (hq.embed_omega hs hw) hC hfin ((hq.embed_mem hs m w).mpr hm)
    (hq.embed_function hs hs')
  intro k hk
  obtain ⟨k,hk0,rfl⟩ := (hq.belongs_embed_iff hs k w).mp hk
  have up : ∃ l, belongs l w ∧ isSubset m l ∧ isSubset k l := by
    rcases ground_ordinal_compare (hw.member_ordinal hm) (hw.member_ordinal hk0) with h | rfl | h
    · exact ⟨k,hk0,(hw.member_ordinal hk0).1 _ h,fun _ v => v⟩
    · exact ⟨m,hm,fun _ v => v,fun _ v => v⟩
    · exact ⟨m,hm,fun _ v => v,(hw.member_ordinal hm).1 _ h⟩
  obtain ⟨l,hl,hml,hkl⟩ := up
  obtain ⟨u,hu,hu',hux⟩ := ((hE x).mp hx).2 _ ((hg.embed_mem ho l w).mpr hl)
  obtain ⟨u,hu0,rfl⟩ := (hg.belongs_embed_iff ho u U).mp (htrace.2.1 u hu)
  obtain ⟨_,g,hgK,hug⟩ := (ht _).mp ((htrace.2.2 u hu0).mpr hu)
  have hx' : functionOn x (hg.embed ho w) := ⟨_,(hB x).mp ((hE x).mp hx).1⟩
  have hr : groundRestriction (hg.embed ho u) x (hg.embed ho l) := ⟨⟨_,hu'⟩,hux⟩
  have sub (i b : M) (hi : isSubset i l) (hb : functionGraph b i w)
      (hbx : isSubset (hg.embed ho b) x) : isSubset (hq.embed hs b) g := by
    have hr' : groundRestriction (hg.embed ho b) x (hg.embed ho i) :=
      ⟨⟨_,hg.embed_function ho hb⟩,hbx⟩
    have hbu := (hg.embed_subset ho b u).mp (hr'.nested hr hx'
      ((hg.embed_subset ho i l).mpr hi)).2
    exact fun _ h => hug _ ((hq.embed_subset hs b u).mpr hbu _ h)
  refine ⟨g,hgK,sub m s hml hs' hsx,?_⟩
  intro i hi
  obtain ⟨i,hik,rfl⟩ := (hq.belongs_embed_iff hs i k).mp hi
  obtain ⟨b,hb,hbx,A,hA,hbA⟩ := hcap i (hw.transitive k hk0 i hik)
  exact ⟨A,hq.embed hs b,hA,hbA,hq.embed_function hs hb,
    sub _ _ ((hw.member_ordinal hl).1 i (hkl i hik)) hb hbx⟩

theorem bound (hcap : GroundListTrace hq hs hg ho w Y x)
    (hw : omegaSet w) (hC : baireSpace C (hq.embed hs w))
    (hB : baireSpace B (hg.embed ho w))
    (hK : groundBranches K C (hq.embed hs w) T)
    (ht : groundCanonicalTree (hq.embed hs U) K T)
    (htrace : GroundSetTrace hq hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hfin : groundFiniteLevels T (hq.embed hs w)) (hx : belongs x E)
    (hh : functionGraph h w w)
    (hold : ∀ f, belongs f K →
      (∀ i, belongs i (hq.embed hs w) → groundListAdmits (hq.embed hs w) Y f i) →
      ∀ i, belongs i (hq.embed hs w) → groundLabelBelow f i (hq.embed hs h) i) :
    ∀ i, belongs i (hg.embed ho w) → groundLabelBelow x i (hg.embed ho h) i := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  intro i hi p q hxp hhq
  obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
  obtain ⟨m,hm,hstep⟩ := hw.1.2 i hi0
  have him := (hstep i).mpr (.inr rfl)
  obtain ⟨s,hs',hsx,_⟩ := hcap m hm
  obtain ⟨f,hf,hsf,hall⟩ := hcap.through_prefix hw hC hB hK ht htrace hE hfin hx hm hs' hsx
  obtain ⟨p',_,hsp,_⟩ := hs'.2 i him
  obtain ⟨q',_,hhq',_⟩ := hh.2 i hi0
  obtain rfl := ((hB x).mp ((hE x).mp hx).1).single hi hxp
    (((hg.embed_graph ho s i p').mpr hsp).mono hsx)
  obtain rfl := (hg.embed_function ho hh).single hi hhq ((hg.embed_graph ho h i q').mpr hhq')
  exact (hg.embed_subset ho p' q').mpr ((hq.embed_subset hs p' q').mp
    (hold f hf hall _ ((hq.embed_mem hs i w).mpr hi0) _ _
      (((hq.embed_graph hs s i p').mpr hsp).mono hsf) ((hq.embed_graph hs h i q').mpr hhq')))

end GroundListTrace
end Michael.Internal
