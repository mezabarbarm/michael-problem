module

public import Michael.Model.GroundTailFactorRealize
public import Michael.Forcing.GroundHistoryUnion

/-!
# Realizing all old initial segments in the actual quotients

A new tail need not have a single ground representative with literal
prefixes. Nevertheless, if an old active condition supplies its letters
up to β, the restriction to β of *one and the same* representative
has the same separative value in Pβ/Gγ as that old condition. This is
proved inside the actual quotient, by lifting common refinements in Gγ.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T C γ β δ w κ K X Y t W₀ I v q : M}

/-- A comparison valid uniformly below v in G yields the separative
comparison inside the actual quotient. -/
theorem GroundFactor.below_of_tail (k : GroundFactor hg ho π S L Q Z)
    (hγl : groundLayer T C w γ P R) (hl : groundLayer T C w β S L)
    (hπ : groundHistoryProjection π S P γ) (hγ : ordinalSet γ)
    (hκ : ordinalSet κ) (hβκ : isSubset β κ) (hT : groundRules T κ C w)
    (hC : functionOn C κ)
    (hs : belongs (hg.embed ho s) Q) (hv : v ∈ G)
    (he : ∀ p, graphAt R p v → ∀ j x y a, ¬belongs j γ →
      graphAt s j x → graphAt q j y → groundHistory a j C w → groundRestriction p a γ →
      groundComparison T j a y x) :
    ∀ u, graphAt Z u (hg.embed ho q) → groundCompatible Z u (hg.embed ho s) := by
  intro u hu
  obtain ⟨r,b',hrb,hb,rfl⟩ := (k.carrier u).mp (k.preorder.2.1 _ _ hu).1
  obtain ⟨d,hd,hsd⟩ := k.active.mp hs
  obtain ⟨a,ha,hav,had⟩ := hg.directed hv hd
  obtain ⟨p,hp,hpa,hpb⟩ := hg.directed ha hb
  obtain ⟨l,hlr,hlp⟩ := k.projection.lift hrb hpb
  have hact := k.active.mpr ⟨p,hp,hlp⟩
  have hlq := k.order.2.2 _ _ _ hlr (k.down hu)
  obtain ⟨hlS,hqS,hlq'⟩ := (hl.2.at_iff _ _).mp hlq
  have hsS := (show functionOn π S from ⟨P,hπ.1⟩).domain hsd
  have hlH := (hl.1 _).mp hlS
  have hqH := (hl.1 _).mp hqS
  have hsH := (hl.1 _).mp hsS
  have hpl := hπ.2 _ _ hlp
  have hds := hπ.2 _ _ hsd
  have hpd := ((hγl.2.at_iff _ _).mp (ho.2.2.1 _ _ _ hpa had)).2.2
  have hpv := ho.2.2.1 _ _ _ hpa hav
  refine ⟨_,k.up hact hlr,k.up hact ((hl.2.at_iff _ _).mpr ⟨hlS,hsS,?_⟩)⟩
  intro j hj e z x hel hz hx
  by_cases hjγ : belongs j γ
  · exact hpd j hjγ e z x (hel.nested hpl hlH.1.1 (hγ.1 j hjγ))
      ((hpl.at_iff hlH.1.1 hjγ z).mpr hz) ((hds.at_iff hsH.1.1 hjγ x).mpr hx)
  · have hγj : isSubset γ j := by
      have ho' := hκ.member (hβκ j hj)
      rcases ground_ordinal_compare hγ ho' with h|rfl|h
      · exact ho'.1 _ h
      · exact fun _ h => h
      · exact (hjγ h).elim
    obtain ⟨y,hy,_⟩ := hqH.1.1.entry hj
    have hzy := hlq' j hj e z y hel hz hy
    have heH := hel.history hlH
    have hyx := he p hpv j x y e hjγ hx hy heH (hpl.nested hel hlH.1.1 hγj)
    obtain ⟨U,hU,hzU⟩ := hlH.1.2 j z hz
    obtain ⟨m,hm,_⟩ := hT.1.entry (hβκ j hj)
    exact ⟨m,hm,(hT.2 _ _ hm e heH U hU z hzU).2.2.1 y x
      (hqH.1.letter hC hU hy) (hsH.1.letter hC hU hx)
      ((groundComparison.at_iff hT.1 hm).mp hzy) ((groundComparison.at_iff hT.1 hm).mp hyx)⟩

variable [Countable M]

/-- Simultaneous realization of all matching active prefixes, modulo
separative equivalence. This includes limits of countable cofinality. -/
theorem groundSumIteration.realize_tail_prefixes (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ)
    (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b) (hm : groundMasterSupply P R w)
    {f : hg.Extension ho.preorder}
    (hf : groundHistory f (hg.embed ho δ) (hg.embed ho C) (hg.embed ho w)) :
    ∃ q c, groundHistory q δ C w ∧ groundRestriction c q γ ∧ c ∈ G ∧
      ∀ β S L π, isSubset γ β → isSubset β δ → groundLayer T C w β S L →
        groundHistoryProjection π S P γ →
        ∀ Q Z, GroundFactor hg ho π S L Q Z →
          ∀ r, groundRestriction r q β → belongs (hg.embed ho r) Q ∧
            ∀ s, belongs (hg.embed ho s) Q →
              (∀ j x, ¬belongs j γ → graphAt s j x → graphAt f (hg.embed ho j) (hg.embed ho x)) →
              (∀ u, graphAt Z u (hg.embed ho r) → groundCompatible Z u (hg.embed ho s)) ∧
              (∀ u, graphAt Z u (hg.embed ho s) → groundCompatible Z u (hg.embed ho r)) := by
  obtain ⟨q,c,hq,hcq,hc,he⟩ := h.realize_tail hs hγl hγ hγδ hδκ hg ho hm hf
  refine ⟨q,c,hq,hcq,hc,?_⟩
  intro β S L π hγβ hβδ hl hπ Q Z k r hr
  have hrS := (hl.1 _).mpr (hr.history hq)
  have hrQ := k.active.mpr ⟨c,hc,(hπ.at_iff hl.1 hrS c).mpr (hcq.nested hr hq.1.1 hγβ)⟩
  refine ⟨hrQ,?_⟩
  intro s hsQ hsf
  obtain ⟨v,hv,_,hvs⟩ := he s hsf
  have hβκ : isSubset β κ := fun j hj => hδκ j (hβδ j hj)
  have e {q s : M} := k.below_of_tail (q := q) (s := s) (v := v) hγl hl hπ hγ hs.second.cardinal.1 hβκ h.1 hs.alphabet.1
  exact ⟨e (q := r) hsQ hv (fun p hp j x y a hj hx hy ha hp' =>
      (hvs p hp j x y a hj hx (hy.mono hr.2) ha hp').1),
    e (q := s) hrQ hv (fun p hp j y x a hj hy hx ha hp' =>
      (hvs p hp j x y a hj hx (hy.mono hr.2) ha hp').2)⟩

end Michael.Internal
