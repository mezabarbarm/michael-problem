module

public import Michael.First.GroundInsertionDense
public import Michael.Forcing.GroundFinitePreservation
public import Michael.Forcing.GroundSuccessorPreservation

/-! # The generic labelling and transfer of the insertion fronts

The generic label is a function in the quotient model, obtained by
separation with the interpreted generic filter as a parameter. All
digit assertions below concern the model's own natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A d X D R a Z : M} {G : Set M}

namespace GroundGeneric

variable (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)

def realizesLabel (y : hg.Extension H.order.preorder) : Prop :=
  functionGraph y (hg.embed H.order w) (hg.embed H.order w) ∧
    ∀ i, belongs i w → ∀ b, (graphAt y (hg.embed H.order i) (hg.embed H.order b) ↔
      ∃ Q ∈ G, ∀ x, belongs x Q → graphAt x i b)

theorem generic_label :
    ∃ y, hg.realizesLabel H y := by
  let ho := H.order
  let _ := hg.zfc ho
  let E := hg.embed ho
  obtain ⟨L,hL⟩ := hg.generic_value ho
  let φ : Code 3 := exQ (belongsF 3 0 ⊓ allQ (impQ (belongsF 4 3) (graphAtF 4 1 2)))
  let r := fun i b => ∃ Q, belongs Q L ∧ ∀ x, belongs x Q → graphAt x i b
  have eq (i b) : φ.Realize default (Fin.snoc (Fin.snoc ![L] i) b) ↔ r i b := by
    simp only [φ,r,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  have base (i b : M) : r (E i) (E b) ↔ ∃ Q ∈ G, ∀ x, belongs x Q → graphAt x i b := by
    constructor
    · rintro ⟨Q,hQ,h⟩
      obtain ⟨P,hP,rfl⟩ := (hL Q).mp hQ
      exact ⟨P,hP,fun x hx => (hg.embed_graph ho x i b).mp
        (h _ ((hg.embed_mem ho x P).mpr hx))⟩
    · rintro ⟨P,hP,h⟩
      refine ⟨E P,(hL _).mpr ⟨P,hP,rfl⟩,fun x hx => ?_⟩
      obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x P).mp hx
      exact (hg.embed_graph ho x i b).mpr (h x hx0)
  have total (i) (hi : belongs i (E w)) : ∃! b, r i b := by
    obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
    obtain ⟨m,hm,hsucc⟩ := H.1.1.1.2 i hi0
    obtain ⟨P,hP,s,hs,hfix⟩ := hg.label_prefix H hm
    obtain ⟨b,_,hb,_⟩ := hs.2 i ((hsucc i).mpr (.inr rfl))
    refine ⟨E b,(base i b).mpr ⟨P,hP,fun x hx => hb.mono (hfix x hx)⟩,?_⟩
    rintro c ⟨Q,hQ,hc⟩
    obtain ⟨Q,hQ0,rfl⟩ := (hL Q).mp hQ
    obtain ⟨U,hU,hUP,hUQ⟩ := hg.directed hP hQ0
    obtain ⟨hUX,⟨x,hx⟩,_⟩ := (H.2.1 U).mp (hg.domain hU)
    have hf := hg.embed_function ho (H.1.label (hUX.1 _ hx))
    have hxp := ((H.2.2.at_iff U P).mp hUP).2.2 x hx
    have hxq := ((H.2.2.at_iff U Q).mp hUQ).2.2 x hx
    exact hf.single hi
      (hc _ ((hg.embed_mem ho x Q).mpr hxq))
      ((hg.embed_graph ho x i b).mpr (hb.mono (hfix x hxp)))
  have bound (i) (hi : belongs i (E w)) (b) (h : r i b) : belongs b (E w) := by
    obtain ⟨Q,hQ,h⟩ := h
    obtain ⟨Q,hQ0,rfl⟩ := (hL Q).mp hQ
    obtain ⟨hQX,⟨x,hx⟩,_⟩ := (H.2.1 Q).mp (hg.domain hQ0)
    exact (hg.embed_function ho (H.1.label (hQX.1 _ hx))).value hi
      (h _ ((hg.embed_mem ho x Q).mpr hx))
  obtain ⟨y,hy,hh⟩ := ground_definable_function (E w) (E w) φ ![L] r eq total bound
  exact ⟨y,hy,fun i hi b => (hh _ ((hg.embed_mem ho i w).mpr hi) _).trans (base i b)⟩

theorem label_space_extension {B : hg.Extension H.order.preorder}
    (hB : baireSpace B (hg.embed H.order w)) :
    groundLabelSpace (hg.embed H.order w) (hg.embed H.order A) (hg.embed H.order d) B := by
  obtain ⟨hw,⟨e,o,b,he,ho,hb,hA⟩,hd,_⟩ := H.1
  exact ⟨hg.embed_omega H.order hw,
    ⟨_,_,_,hg.embed_empty H.order he,hg.embed_successor H.order ho,
      (hg.embed_doubleton H.order b e o).mpr hb,hg.embed_sequences H.order hw hA⟩,
    hg.embed_injection H.order hd,hB⟩

theorem embed_below {f i g j : M} (ho : forcingOrder D R X)
    (h : groundLabelBelow f i g j) :
    groundLabelBelow (hg.embed ho f) (hg.embed ho i) (hg.embed ho g) (hg.embed ho j) := by
  intro x y hx hy
  obtain ⟨u,x',hf,hu,rfl⟩ := (hg.graph_embed_iff ho f _ _).mp hx
  obtain ⟨v,y',hfy,hv,rfl⟩ := (hg.graph_embed_iff ho g _ _).mp hy
  obtain rfl := hg.embed_injective ho hu
  obtain rfl := hg.embed_injective ho hv
  exact (hg.embed_subset ho x' y').mpr (h x' y' hf hfy)

theorem embed_front {k u z N y : M} (hk : belongs k w) (hu : functionOn u k)
    (hf : groundLabelFront d a z N u y) :
    groundLabelFront (hg.embed H.order d) (hg.embed H.order a) (hg.embed H.order z)
      (hg.embed H.order N) (hg.embed H.order u) (hg.embed H.order y) := by
  let ho := H.order
  let _ := hg.zfc ho
  rintro i ⟨b,hb⟩ hn s ⟨j,hj,hs⟩
  obtain ⟨i,b,hub,rfl,rfl⟩ := (hg.graph_embed_iff ho u i b).mp hb
  have hik := hu.domain hub
  obtain ⟨l,_,hl⟩ := H.1.1.1.2 i (H.1.1.transitive k hk i hik)
  obtain rfl := hj.unique (hg.embed_successor ho hl)
  have hlk : isSubset l k := by
    intro c hc
    rcases (hl c).mp hc with h | rfl
    · exact (H.1.1.member_ordinal hk).1 i hik _ h
    · exact hik
  obtain ⟨t,ht,_⟩ := hu.restrict hlk
  obtain ⟨B,hB⟩ := hu
  obtain ⟨C,hC⟩ := ht.1
  have st : s = hg.embed ho t := hs.unique ⟨_,hg.embed_function ho hB⟩
    ⟨⟨_,hg.embed_function ho hC⟩,(hg.embed_subset ho t u).mpr ht.2⟩
  subst s
  rcases hf i ⟨b,hub⟩ ((hg.embed_subset ho N i).mp hn) t ⟨l,hl,ht⟩ with h | ⟨r,hr,h⟩
  · exact .inl (hg.embed_below ho h)
  · exact .inr ⟨_,(hg.embed_graph ho d t r).mpr hr,hg.embed_below ho h⟩

theorem realizesLabel.insertion {hg : GroundGeneric D R G} {H : groundLabelOrder w A d X D R}
    {y : hg.Extension H.order.preorder} (hy : hg.realizesLabel H y)
    (ha : functionGraph a w w) (hZ : groundInsertionFamily w a Z) :
    ∃ z N, belongs z Z ∧ functionGraph z w w ∧ groundUltraMono z ∧ belongs N w ∧
      groundLabelInsert (hg.embed H.order w) (hg.embed H.order A) (hg.embed H.order d)
        (hg.embed H.order a) (hg.embed H.order z) (hg.embed H.order N) y := by
  let ho := H.order
  let _ := hg.zfc ho
  obtain ⟨B,hB,_⟩ := ground_functions (hg.embed ho w) (hg.embed ho w)
  have hspace := hg.label_space_extension H (B := B) hB
  obtain ⟨z,N,hz,hf,hmono,hN,P,_,hall⟩ := hg.insertion_fronts H ha hZ
  refine ⟨z,N,hz,hf,hmono,hN,fun k hk => ?_⟩
  obtain ⟨k,hk0,rfl⟩ := (hg.belongs_embed_iff ho k w).mp hk
  obtain ⟨Q,hQ,_,u,m,s,hu,huk,hm,hbound,hs,h⟩ := hall k hk0
  obtain ⟨_,⟨x,hx⟩,_⟩ := (H.2.1 Q).mp (hg.domain hQ)
  obtain ⟨hsx,hfront⟩ := h x hx
  obtain ⟨C,huC⟩ := huk
  have hu' : functionOn (hg.embed ho u) (hg.embed ho k) := ⟨_,hg.embed_function ho huC⟩
  refine ⟨hg.embed ho u,(hg.embed_mem ho u A).mpr hu,hu',?_⟩
  have hb : groundLabelBound (hg.embed ho d) (hg.embed ho k) (hg.embed ho m) := by
    intro v j l hdl hv hj
    obtain ⟨v,l,hdl0,rfl,rfl⟩ := (hg.graph_embed_iff ho d v l).mp hdl
    obtain ⟨j0,hj0,hv0⟩ := H.1.address (H.1.indexDomain.domain hdl0)
    obtain ⟨C,hc⟩ := hv0
    have ej : j = hg.embed ho j0 := by
      apply extensionality
      intro i
      constructor
      · intro hi
        obtain ⟨c,hc',_⟩ := hv.entry hi
        exact (show functionOn _ _ from ⟨_,hg.embed_function ho hc⟩).domain hc'
      · intro hi
        obtain ⟨c,_,hc',_⟩ := (hg.embed_function ho hc).2 i hi
        exact hv.domain hc'
    subst j
    exact (hg.embed_mem ho l m).mpr
      (hbound v j0 l hdl0 ⟨C,hc⟩ ((hg.embed_subset ho j0 k).mp hj))
  have hsy : isSubset (hg.embed ho s) y := by
    intro pair hp
    obtain ⟨p,hp0,rfl⟩ := (hg.belongs_embed_iff ho pair s).mp hp
    obtain ⟨i,hi,b,_,hpair⟩ := hs.1 p hp0
    apply (graphAt_iff ((hg.embed_pair ho p i b).mpr hpair) y).mp
    apply (hy.2 i (H.1.1.transitive m hm i hi) b).mpr
    exact ⟨Q,hQ,fun x' hx' => ⟨p,(h x' hx').1 p hp0,hpair⟩⟩
  exact (hg.embed_front H hk0 ⟨C,huC⟩ hfront).transfer hspace hb hu' hk
    ((hB y).mpr hy.1) ⟨_,hg.embed_function ho hs⟩ ((hg.embed_subset ho s x).mpr hsx) hsy

end GroundGeneric
end Michael.Internal
