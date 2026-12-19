module

public import Michael.Forcing.GroundConeSets

/-! # Compactness of bounded pieces of an eventual downward closure -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {D K B w N k : M}

theorem groundConePiece.closed (h : groundConePiece D K B w N k)
    (hk : baireCompact K B w) (hw : omegaSet w) (hKB : isSubset K B)
    (hN : belongs N w) : groundPrefixClosed D B w := by
  intro z hz happrox
  have hb : groundPrefixBound z N k := by
    intro i hi a hza
    obtain ⟨m,hm,hstep⟩ := hw.1.2 i (hw.transitive N hN i hi)
    obtain ⟨x,hx,hzx⟩ := happrox m hm
    exact ((h x).mp hx).2.1 i hi a ((hzx i ((hstep i).mpr (.inr rfl)) a).mp hza)
  obtain ⟨L,H,hH,hH'⟩ := ground_function w (groundViolationF 4 0 1 2 3) ![B,z,N] (by
    intro m _
    simp only [realize_groundViolation]
    exact ground_violation B z N m)
  have hh (i V : M) (hi : belongs i w) (hiV : graphAt H i V) : groundViolation V B z N i :=
    (realize_groundViolation _ _ _ _ _ _ _).mp ((hH' i hi V).mp hiV)
  have hHon : functionOn H w := ⟨L,hH.1⟩
  have hopen (i : M) (hi : belongs i w) (V : M) (hiV : graphAt H i V) :
      baireOpen V B w := (hh i V hi hiV).open hi
  have hmono (i j : M) (hi : belongs i w) (hj : belongs j w) (hij : belongs i j)
      (V E : M) (hiV : graphAt H i V) (hjE : graphAt H j E) : isSubset V E :=
    (hh i V hi hiV).mono (hh j E hj hjE) ((hw.member_ordinal hj).1 i hij)
  have hmiss (m : M) (hm : belongs m w) (V : M) (hmV : graphAt H m V) :
      ∃ y, belongs y K ∧ ¬belongs y V := by
    obtain ⟨x,hx,hzx⟩ := happrox m hm
    obtain ⟨_,_,y,hy,hxy⟩ := (h x).mp hx
    refine ⟨y,hy,fun hyV => ?_⟩
    obtain ⟨_,i,hi,hin,a,b,hza,hyb,hn⟩ := (hh m V hm hmV y).mp hyV
    exact hn (hxy i (hw.transitive m hm i hi) hin a b ((hzx i hi a).mp hza) hyb)
  obtain ⟨y,hy,havoid⟩ := hk.nested_nonempty hw hHon hopen hmono hmiss
  refine (h z).mpr ⟨hz,hb,y,hy,fun i hi hin a b hza hyb => ?_⟩
  by_contra hn
  obtain ⟨m,hm,hstep⟩ := hw.1.2 i hi
  obtain ⟨V,_,hmV,_⟩ := hH.1.2 m hm
  exact havoid m V hmV ((hh m V hm hmV y).mpr
    ⟨hKB y hy,i,(hstep i).mpr (.inr rfl),hin,a,b,hza,hyb,hn⟩)

theorem groundConePiece.coordinateFinite (h : groundConePiece D K B w N k)
    (hk : baireCompact K B w) (hw : omegaSet w) (hB : baireSpace B w)
    (hKB : isSubset K B) (hkw : belongs k w) : groundCoordinateFinite D w := by
  intro i hi
  by_cases hiN : belongs i N
  · exact ⟨k,groundFinite.omega_member hkw,fun z hz a hza =>
      ((h z).mp hz).2.1 i hiN a hza⟩
  · obtain ⟨A,hAf,hA⟩ := hk.coordinateFinite hw hB hKB i hi
    obtain ⟨E,hE,_⟩ := ground_intersection_set A w
    have hEf : groundFinite E w := hAf.of_subset (fun a ha => ((hE a).mp ha).1)
    obtain ⟨c,hc,hEc⟩ := hEf.bounded hw (fun a ha => ((hE a).mp ha).2)
    refine ⟨c,groundFinite.omega_member hc,fun z hz a hza => ?_⟩
    obtain ⟨hzB,_,y,hy,hzy⟩ := (h z).mp hz
    have hyf := (hB y).mp (hKB y hy)
    obtain ⟨b,hb,hyb,_⟩ := hyf.2 i hi
    have hab := hzy i hi hiN a b hza hyb
    have hbc := hEc b ((hE b).mpr ⟨hA y hy b hyb,hb⟩)
    exact (hw.member_ordinal (((hB z).mp hzB).value hi hza)).subset_mem
      (hw.member_ordinal hb) (hw.member_ordinal hc) hab hbc

theorem groundConePiece.compact (h : groundConePiece D K B w N k)
    (hk : baireCompact K B w) (hw : omegaSet w) (hB : baireSpace B w)
    (hKB : isSubset K B) (hN : belongs N w) (hkw : belongs k w) :
    baireCompact D B w :=
  (h.closed hk hw hKB hN).compact hw hB (fun z hz => ((h z).mp hz).1)
    (h.coordinateFinite hk hw hB hKB hkw)

end Michael.Internal
