module

public import Michael.Model.GroundMichaelAssemblyBranches

/-! # The final compact set from the canonical tree in a component

Transfer of old branches requires only the forward trace. For new
branches we use the reverse trace as well, on lists of finite sequences.
No assumption is made that a new branch belongs to the old compact set.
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


theorem groundCheckedTrace.lift_branch (h : groundCheckedTrace e a U T V)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w)
    (tr : GroundTailTrace e a) (hw : omegaSet w)
    (hC : baireSpace C (e w)) (hB : baireSpace B (a w))
    (hK : groundBranches K C (e w) T) (hE : groundBranches E B (a w) V)
    (hz : belongs z K) :
    ∃ y, belongs y E ∧ ∀ i, belongs i w → ∀ j, belongs j w →
      (graphAt z (e i) (e j) ↔ graphAt y (a i) (a j)) := by
  obtain ⟨y,hy,he⟩ := tr.function_graph c k ((hC z).mp ((hK z).mp hz).1)
  refine ⟨y,(hE _).mpr ⟨(hB _).mpr hy,?_⟩,he⟩
  intro i hi
  obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
  obtain ⟨s,hs,hsf,hsz⟩ := ((hK _).mp hz).2 _ ((c.mem _ _).mpr hi0)
  obtain ⟨s,hs0,rfl⟩ := (c.members _ _).mp (h.1 _ hs)
  have hsf0 := c.pull_function hsf
  refine ⟨a s,(h.2.2 _ hs0).mp hs,k.push_function hsf0,?_⟩
  intro t ht
  obtain ⟨t,ht0,rfl⟩ := (k.members _ _).mp ht
  obtain ⟨p,hp,q,hq,hpq⟩ := hsf0.1 _ ht0
  apply (graphAt_iff ((k.pair _ _ _).mpr hpq) y).mp
  exact (he p (hw.transitive _ hi0 _ hp) q hq).mp
    ⟨_,hsz _ ((c.mem _ _).mpr ht0),(c.pair _ _ _).mpr hpq⟩

omit [N ⊨ ZFC.theory] [D ⊨ ZFC.theory] in
theorem GroundTailCheck.lift_le {z' : N}
    (c : GroundTailCheck e w) (k : GroundTailCheck a w)
    (hx : functionGraph x (a w) (a w)) (hv : functionGraph v (a w) (a w))
    (hf : ∀ i, belongs i w → ∀ j, belongs j w →
      (graphAt z (e i) (e j) ↔ graphAt x (a i) (a j)))
    (hg : ∀ i, belongs i w → ∀ j, belongs j w →
      (graphAt z' (e i) (e j) ↔ graphAt v (a i) (a j)))
    (hz : groundEventuallyLE z z' (e w)) : groundEventuallyLE x v (a w) := by
  obtain ⟨n,hn,hle⟩ := hz
  obtain ⟨n,hn0,rfl⟩ := (c.members _ _).mp hn
  refine ⟨a n,(k.mem _ _).mpr hn0,?_⟩
  intro i hi hin p q hp hq
  obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
  obtain ⟨p,hp0,rfl⟩ := (k.members _ _).mp (hx.value hi hp)
  obtain ⟨q,hq0,rfl⟩ := (k.members _ _).mp (hv.value hi hq)
  exact (k.subset _ _).mpr ((c.subset _ _).mp (hle _ ((c.mem _ _).mpr hi0)
    (fun h => hin ((k.mem _ _).mpr ((c.mem _ _).mp h))) _ _
    ((hf i hi0 p hp0).mpr hp) ((hg i hi0 q hq0).mpr hq)))

variable {P R t A L b F : M} {G : Set M}
theorem GroundProjection.lift_checked_trace (π : GroundProjection F P R A L)
    (ho : forcingOrder P R t) (hs : forcingOrder A L b) (hg : GroundGeneric P R G) :
    GroundTailTrace ((hg.project ho.preorder π).embed hs) (hg.embed ho) := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc hs
  intro X Y
  obtain ⟨W,hW⟩ := ground_separate (hq.embed hs X) (belongsF 1 0) ![Y]
  simp only [realize_belongs] at hW
  obtain ⟨V,ht,_⟩ := π.lift_subset ho hs hg (A := X) (X := W) (fun t ht => ((hW t).mp ht).1)
  refine ⟨V,ht.2.1,?_⟩
  intro i hi
  exact Iff.trans (show belongs (hq.embed hs i) Y ↔ belongs (hq.embed hs i) W from
    ⟨fun hy => (hW _).mpr ⟨(hq.embed_mem hs _ _).mpr hi,hy⟩,fun hy => ((hW _).mp hy).2⟩)
    (ht.2.2 i hi)

variable [Countable M]
set_option maxHeartbeats 1200000 in
theorem GroundProjection.compact_across_trace (π : GroundProjection F P R A L)
    (ho : forcingOrder P R t) (hs : forcingOrder A L b) (hg : GroundGeneric P R G)
    (hl : (hg.project ho.preorder π).hasFactorLaver hs F P R w)
    (c : GroundTailCheck e w)
    (tr : GroundTailTrace e ((hg.project ho.preorder π).embed hs))
    (back : GroundTailTrace ((hg.project ho.preorder π).embed hs) e)
    (hw : omegaSet w) (hU : groundSequences U w w)
    (hTU : isSubset T (e U)) (hfin : groundFiniteLevels T (e w))
    {B : hg.Extension ho.preorder} (hB : baireSpace B (hg.embed ho w)) :
    ∃ V E, groundCheckedTrace e (hg.embed ho) U T V ∧
      groundBranches E B (hg.embed ho w) V ∧ baireCompact E B (hg.embed ho w) ∧
      ∀ x, belongs x E → ∀ g, groundWidth (e w) g →
        ∃ Y, groundSlalom (e w) g Y ∧ groundCheckedLists e (hg.embed ho) w Y x := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc hs
  let _ := hg.zfc ho
  let k := hq.tail_check hs hw
  obtain ⟨T',hT',hTT'⟩ := tr U T
  have htr : groundCheckedTrace e (hq.embed hs) U T T' := ⟨hTU,hT',hTT'⟩
  have hfin' := htr.finiteLevels c k hfin
  obtain ⟨V,hV,_⟩ := π.lift_subset ho hs hg hT'
  obtain ⟨E,hE,_⟩ := ground_branches B (hg.embed ho w) V
  refine ⟨V,E,⟨hTU,hV.2.1,fun i hi => (hTT' _ hi).trans (hV.2.2 _ hi)⟩,hE,
    hE.compact (hg.embed_omega ho hw) hB (hV.finiteLevels hw hfin'),?_⟩
  intro x hx g hwg
  obtain ⟨g',hwg',he⟩ := tr.width c k hwg
  obtain ⟨Y',hY',hcap⟩ := π.capture_branch_of_factor_laver ho hs hg hl hV hE hfin' hx hwg'
  obtain ⟨Y,hY,hYY'⟩ := back.slalom k c hwg' hwg (fun i hi j hj => (he i hi j hj).symm) hY' U
  refine ⟨Y,hY,?_⟩
  intro i hi
  obtain ⟨u,hu,hsx,X,hX,hXu⟩ := hcap i hi
  exact ⟨u,hu,hsx,hYY' i hi u ((hU _).mpr ⟨_,hi,hu⟩) X hX hXu⟩

end Michael.Internal
