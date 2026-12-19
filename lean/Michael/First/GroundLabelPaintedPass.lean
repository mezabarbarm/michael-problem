module

public import Michael.First.GroundLabelPackets

/-!
# Narrowing the colors attached to an analytic test

Pack both the color code and the witness for the test into a single
real. The first component of the pair is read continuously, so the
closed projection theorem controls it after narrowing.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelRepaint (X P C r y : M) : Prop :=
  ∃ a z, belongs a X ∧ belongs z X ∧ atomLookup P r a z ∧ graphAt C a y

def groundLabelRepaintF (X P C r y : Fin n) : Code n :=
  exQ (exQ (belongsF (Fin.last n).castSucc X.castSucc.castSucc ⊓ (belongsF (Fin.last (n+1))
    X.castSucc.castSucc ⊓ (atomLookupF P.castSucc.castSucc r.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1)) ⊓ graphAtF C.castSucc.castSucc (Fin.last n).castSucc
    y.castSucc.castSucc))))

theorem realize_groundLabelRepaint (X P C r y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRepaintF X P C r y).Realize env vec ↔ groundLabelRepaint (vec X) (vec P) (vec C)
      (vec r) (vec y) := by
  simp only [groundLabelRepaintF, groundLabelRepaint, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_atomLookup, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

structure groundBaireLevels (w X D : M) : Prop where
  levels : groundLabelLevels w X D
  at_iff : ∀ x m y, atomLookup D x m y ↔
    belongs x X ∧ belongs m w ∧ belongs y X ∧ samePrefix x y m

variable [M ⊨ ZFC.theory] {w X B E C P D R S Y H A d v g : M}

theorem ground_baire_levels (w X : M) : ∃ D, groundBaireLevels w X D := by
  let φ : Code 2 := exQ (exQ (pairCodeF 1 2 3 ⊓ samePrefixF 0 3 2))
  obtain ⟨D,hD⟩ := ground_definable_ternary X w X φ (default : Fin 0 → M)
    (fun x m y => samePrefix x y m) (by
      intro a b
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_samePrefix]
      rfl)
  refine ⟨D,⟨fun _ hx _ hm => (hD _ _ _).mpr ⟨hx,hm,hx,.refl _ _⟩,?_⟩,hD⟩
  intro p q m n hn hm hmn
  obtain ⟨hp,_,hq,hpq⟩ := (hD _ _ _).mp hn
  exact (hD _ _ _).mpr ⟨hp,hm,hq,fun i hi => hpq _ (hmn _ hi)⟩

theorem groundLabelColors.repaint (P : M)
    (hC : groundLabelColors w X B E C) :
    ∃ F, ∀ r y, graphAt F r y ↔ belongs r X ∧ groundLabelRepaint X P C r y := by
  obtain ⟨Y,hY,_⟩ := ground_functions w B
  obtain ⟨F,hF⟩ := ground_definable_relation X Y
    (groundLabelRepaintF 0 1 2 3 4) ![X,P,C] (groundLabelRepaint X P C)
    (fun _ _ => realize_groundLabelRepaint _ _ _ _ _ _ _)
  refine ⟨F,fun r y => (hF _ _).trans ⟨fun h => ⟨h.1,h.2.2⟩,?_⟩⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,(hY _).mpr ?_,h⟩
  obtain ⟨_,_,_,_,_,hy⟩ := h
  exact (hC.word _ _ hy).1

theorem groundLabelTrial.colored (hw : omegaSet w) (hX : groundFunctions X w w)
    (hD : groundBaireLevels w X D) (hR : groundLabelTrial w X X D R)
    (hC : groundLabelColors w X B E C) (hg : groundWidth w g)
    (hlarge : ∀ f, belongs f X → ∃ x a z, belongs x X ∧ belongs a X ∧ belongs z X ∧
      atomLookup R x a z ∧ groundLabelEscapes x f w) :
    ∃ I, groundSlalom w g I ∧ ∀ f, belongs f X →
      ∃ x a z y, belongs x X ∧ belongs a X ∧ belongs z X ∧ atomLookup R x a z ∧
        graphAt C a y ∧ groundSlalomCovers I y ∧ groundLabelEscapes x f w := by
  obtain ⟨P,hP⟩ := ground_baire_pair hw hX
  obtain ⟨F,hF⟩ := hC.repaint P
  let φ : Code 5 :=
    exQ (exQ (pairCodeF 4 5 6 ⊓ groundLabelProjectedF 0 1 2 5 6))
  obtain ⟨Q,hQ⟩ := ground_definable_ternary w X X φ ![X,P,R]
    (fun _ x r => groundLabelProjected X P R x r) (by
      intro p b
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
        realize_groundLabelProjected]
      rfl)
  obtain ⟨e,he,_⟩ := hw.1.1
  have hq : groundLabelLarge w X Q e := by
    intro f hf
    obtain ⟨x,a,z,hx,ha,hz,hr,hesc⟩ := hlarge _ hf
    obtain ⟨r,hrr,hp⟩ := hP.write a z ha hz
    exact ⟨x,r,hx,hrr,(hQ _ _ _).mpr ⟨he,hx,hrr,a,z,ha,hz,hp,hr⟩,hesc⟩
  have hcl : groundLabelSectionClosed w X Q e := by
    intro x r hx hr hnear
    obtain ⟨a,z,ha,hz,hp⟩ := hP.read _ hr
    refine (hQ _ _ _).mpr ⟨he,hx,hr,a,z,ha,hz,hp,hR _ hx _ _ ha hz ?_⟩
    intro m hm
    obtain ⟨k,hk,hmod⟩ := hP.modulus _ hm
    obtain ⟨n,hn,hmn,hkn⟩ := hw.bound_step hm hk
    obtain ⟨x',r',hx',_,hq',hxx,hrr⟩ := hnear _ hn
    obtain ⟨_,_,_,a',z',ha',hz',hp',hr'⟩ := (hQ _ _ _).mp hq'
    exact ⟨x',a',z',hx',ha',hz',hr',(hD.at_iff _ _ _).mpr
      ⟨hx,hm,hx',fun i hi => hxx _ (hmn _ hi)⟩,
      hmod _ _ _ _ _ _ (fun i hi => hrr _ ((hw.member_ordinal hn).1 _ hkn _ hi)) hp hp'⟩
  have hpaint : groundLabelPaint w X Q e B F := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x r _ hr _
      obtain ⟨a,z,ha,hz,hp⟩ := hP.read _ hr
      obtain ⟨y,hy,_⟩ := hC.graph.entry ha
      exact ⟨y,(hF _ _).mpr ⟨hr,a,z,ha,hz,hp,hy⟩⟩
    · intro r y hy
      obtain ⟨_,_,_,_,_,_,hc⟩ := (hF _ _).mp hy
      exact (hC.word _ _ hc).1
    · intro i hi
      obtain ⟨V,hV,_⟩ := hC.alphabet.1.entry hi
      refine ⟨V,(hC.alphabet.2 _ _ hV).2.1,?_⟩
      intro _ _ _ _ _ _ _ hy ha
      obtain ⟨_,_,_,_,_,_,hc⟩ := (hF _ _).mp hy
      exact (hC.word _ _ hc).2 _ _ _ ha hV
    · intro m hm
      obtain ⟨k,hk,hmod⟩ := hP.modulus _ hm
      refine ⟨k,hk,?_⟩
      intro r r' y y' hrr hy hy'
      obtain ⟨_,_,_,_,_,hp,hc⟩ := (hF _ _).mp hy
      obtain ⟨_,_,_,_,_,hp',hc'⟩ := (hF _ _).mp hy'
      exact hC.same _ _ _ _ _ (hmod _ _ _ _ _ _ hrr hp hp').1 hc hc'
  obtain ⟨I,hI,ht⟩ := hq.narrow hw hX hcl hpaint hg
  refine ⟨I,hI,?_⟩
  intro f hf
  obtain ⟨x,r,y,hx,_,hq',hy,hcov,hesc⟩ := ht _ hf
  obtain ⟨_,_,_,a,z,ha,hz,hp,hr⟩ := (hQ _ _ _).mp hq'
  obtain ⟨_,a',_,ha',_,hp',hc'⟩ := (hF _ _).mp hy
  have heq : a = a' := by
    apply (show functionOn a w from ⟨w,(hX a).mp ha⟩).ext ⟨w,(hX a').mp ha'⟩
    intro i hi b
    obtain ⟨m,hm,him⟩ := hw.1.2 i hi
    obtain ⟨_,_,hmod⟩ := hP.modulus _ hm
    exact (hmod _ _ _ _ _ _ (.refl _ _) hp hp').1 i ((him _).mpr (.inr rfl)) b
  exact ⟨x,a,z,y,hx,ha,hz,hr,heq.symm ▸ hc',hcov,hesc⟩

theorem groundLabelPassAnalytic.colored (L : groundLabelSpace w A d X)
    (hv : groundLabelPassAnalytic w A d X v) (hD : groundBaireLevels w X D)
    (hY : groundLabelProduct w X D X Y H) (hS : groundLabelTrial w X Y H S)
    (hC : groundLabelColors w X B E C) (hg : groundWidth w g)
    (hlarge : ∀ f, belongs f X → ∃ x a b, belongs x X ∧ belongs a X ∧ pairCode b x a ∧
      groundLabelPass w A d X v S b ∧ groundLabelEscapes x f w) :
    ∃ I, groundSlalom w g I ∧ ∀ f, belongs f X →
      ∃ x a b y, belongs x X ∧ belongs a X ∧ pairCode b x a ∧ groundLabelPass w A d X v S b ∧
        graphAt C a y ∧ groundSlalomCovers I y ∧ groundLabelEscapes x f w := by
  obtain ⟨G,hG,he⟩ := hv Y H S hY.levels hS
  obtain ⟨R,hR,hr⟩ := hG.uncurry hY
  have hlarge' (f : M) (hf : belongs f X) : ∃ x a z, belongs x X ∧ belongs a X ∧ belongs z X ∧
      atomLookup R x a z ∧ groundLabelEscapes x f w := by
    obtain ⟨x,a,b,hx,ha,hb,hpass,hesc⟩ := hlarge _ hf
    obtain ⟨z,hz,hz'⟩ := (he _ ((hY.product _).mpr ⟨x,hx,a,ha,hb⟩)).mp hpass
    exact ⟨x,a,z,hx,ha,hz,(hr _ _ _ hx ha hz).mpr ⟨b,hb,hz'⟩,hesc⟩
  obtain ⟨I,hI,ht⟩ := hR.colored L.1 L.labels hD hC hg hlarge'
  refine ⟨I,hI,?_⟩
  intro f hf
  obtain ⟨x,a,z,y,hx,ha,hz,hR',hrest⟩ := ht _ hf
  obtain ⟨b,hb,hz'⟩ := (hr _ _ _ hx ha hz).mp hR'
  exact ⟨x,a,b,y,hx,ha,hb,(he _ ((hY.product _).mpr ⟨x,hx,a,ha,hb⟩)).mpr ⟨z,hz,hz'⟩,hrest⟩

end Michael.Internal
