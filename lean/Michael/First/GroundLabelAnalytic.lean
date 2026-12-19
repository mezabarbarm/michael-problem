module

public import Michael.First.GroundLabelSignal

/-!
# Closed representations of the unboundedness operator

The parameter is allowed to range over an arbitrary space with a
decreasing countable system of neighborhoods. This permits internal
induction on the length of a list of demands.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelLevels (w Y D : M) : Prop :=
  (∀ p, belongs p Y → ∀ m, belongs m w → atomLookup D p m p) ∧ ∀ p q m n, atomLookup D p n q →
    belongs m w → isSubset m n → atomLookup D p m q

def groundLabelLevelsF (w Y D : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) Y.castSucc) (allQ (impQ (belongsF (Fin.last (n+1))
    w.castSucc.castSucc) (atomLookupF D.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
    (Fin.last n).castSucc)))) ⊓ allQ (allQ (allQ (allQ (impQ (atomLookupF (l4 D) (l3 (Fin.last n))
    (Fin.last (n+3)) (Fin.last (n+1)).castSucc.castSucc) (impQ (belongsF (Fin.last (n+2)).castSucc
    (l4 w)) (impQ (isSubsetF (Fin.last (n+2)).castSucc (Fin.last (n+3))) (atomLookupF (l4 D) (l3
    (Fin.last n)) (Fin.last (n+2)).castSucc (Fin.last (n+1)).castSucc.castSucc)))))))

theorem realize_groundLabelLevels (w Y D : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLevelsF w Y D).Realize env vec ↔ groundLabelLevels (vec w) (vec Y) (vec D) := by
  simp only [groundLabelLevelsF, groundLabelLevels, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_atomLookup,
    realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTrial (w X Y D R : M) : Prop :=
  ∀ p, belongs p Y → ∀ x z, belongs x X → belongs z X → (∀ m, belongs m w → ∃ q u v, belongs q Y ∧
    belongs u X ∧ belongs v X ∧ atomLookup R q u v ∧ atomLookup D p m q ∧ samePrefix x u m ∧
    samePrefix z v m) → atomLookup R p x z

def groundLabelTrialF (w X Y D R : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) Y.castSucc) (allQ (allQ (impQ (belongsF (Fin.last
    (n+1)).castSucc (l3 X)) (impQ (belongsF (Fin.last (n+2)) (l3 X)) (impQ (allQ (impQ (belongsF
    (Fin.last (n+3)) (l4 w)) (exQ (exQ (exQ (belongsF (Fin.last (n+4)).castSucc.castSucc (l7 Y) ⊓
    (belongsF (Fin.last (n+5)).castSucc (l7 X) ⊓ (belongsF (Fin.last (n+6)) (l7 X) ⊓ (atomLookupF
    (l7 R) (Fin.last (n+4)).castSucc.castSucc (Fin.last (n+5)).castSucc (Fin.last (n+6)) ⊓
    (atomLookupF (l7 D) (l6 (Fin.last n)) (l3 (Fin.last (n+3))) (Fin.last (n+4)).castSucc.castSucc
    ⊓ (samePrefixF (l5 (Fin.last (n+1))) (Fin.last (n+5)).castSucc (l3 (Fin.last (n+3))) ⊓
    samePrefixF (l4 (Fin.last (n+2))) (Fin.last (n+6)) (l3 (Fin.last (n+3))))))))))))))
    (atomLookupF (l3 R) (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last
    (n+2)))))))))

theorem realize_groundLabelTrial (w X Y D R : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTrialF w X Y D R).Realize env vec ↔ groundLabelTrial (vec w) (vec X) (vec Y) (vec
      D) (vec R) := by
  simp only [groundLabelTrialF, groundLabelTrial, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_atomLookup, realize_samePrefix, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelWitness (w X Y D G : M) : Prop :=
  ∀ p, belongs p Y → ∀ z, belongs z X → (∀ m, belongs m w → ∃ q v, belongs q Y ∧ belongs v X ∧
    graphAt G q v ∧ atomLookup D p m q ∧ samePrefix z v m) → graphAt G p z

def groundLabelWitnessF (w X Y D G : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) Y.castSucc) (allQ (impQ (belongsF (Fin.last (n+1))
    X.castSucc.castSucc) (impQ (allQ (impQ (belongsF (Fin.last (n+2)) (l3 w)) (exQ (exQ (belongsF
    (Fin.last (n+3)).castSucc (l5 Y) ⊓ (belongsF (Fin.last (n+4)) (l5 X) ⊓ (graphAtF (l5 G)
    (Fin.last (n+3)).castSucc (Fin.last (n+4)) ⊓ (atomLookupF (l5 D) (l4 (Fin.last n)) (Fin.last
    (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc ⊓ samePrefixF (l3 (Fin.last (n+1)))
    (Fin.last (n+4)) (Fin.last (n+2)).castSucc.castSucc)))))))) (graphAtF G.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1)))))))

theorem realize_groundLabelWitness (w X Y D G : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWitnessF w X Y D G).Realize env vec ↔ groundLabelWitness (vec w) (vec X) (vec Y)
      (vec D) (vec G) := by
  simp only [groundLabelWitnessF, groundLabelWitness, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_graphAt, realize_atomLookup, realize_samePrefix, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundSignalCluster (w X c P E e T b Y D R p r : M) : Prop :=
  ∀ m, belongs m w → ∃ q v, belongs q Y ∧ belongs v X ∧
    groundLabelSignal w X c P E e T b R q v ∧ atomLookup D p m q ∧ samePrefix r v m

variable {w X c P E e T b Y D R p r s t U f x z k m j o a : M}

theorem groundLabelTrial.sectionClosed (hd : groundLabelLevels w Y D)
    (h : groundLabelTrial w X Y D R) (hp : belongs p Y) :
    groundLabelSectionClosed w X R p := by
  intro x z hx hz hnear
  apply h _ hp _ _ hx hz
  intro i hi
  obtain ⟨u,v,hu,hv,hR,hs⟩ := hnear _ hi
  exact ⟨p,u,v,hp,hu,hv,hR,hd.1 _ hp _ hi,hs⟩

theorem groundLabelActive.transfer {g : M} (he : belongs e m)
    (hs : samePrefix f g m) (ha : groundLabelActive e f k) : groundLabelActive e g k := by
  obtain ⟨a,ha,hk⟩ := ha
  exact ⟨a,(hs _ he _).mp ha,hk⟩

variable [M ⊨ ZFC.theory]

theorem groundSignalCluster.both (L : groundLabelLayout w X c P E e T b)
    (hd : groundLabelLevels w Y D)
    (h : groundSignalCluster w X c P E e T b Y D R p r)
    (hs : belongs s T) (ht : belongs t T) (hm : belongs m w)
    {g u v : M} (hrec : groundLabelRecord w X c P r s f x z)
    (hrec' : groundLabelRecord w X c P r t g u v) :
    ∃ q r' f' x' z' g' u' v', belongs q Y ∧ atomLookup D p m q ∧
      groundLabelSignal w X c P E e T b R q r' ∧
      groundLabelRecord w X c P r' s f' x' z' ∧ groundLabelRecord w X c P r' t g' u' v' ∧
      samePrefix f f' m ∧ samePrefix x x' m ∧ samePrefix z z' m ∧ samePrefix g g' m := by
  have hw := L.omega
  obtain ⟨k,hk,hs'⟩ := L.array.record_modulus hw L.pair hs hm
  obtain ⟨l,hl,ht'⟩ := L.array.record_modulus hw L.pair ht hm
  obtain ⟨i,hi,hki,hli⟩ := hw.bound_step hk hl
  obtain ⟨n,hn,hmn,hin⟩ := hw.bound_step hm hi
  obtain ⟨q,r',hq,hr',hsig,hpq,hrr'⟩ := h n hn
  obtain ⟨f',x',z',hrow⟩ := L.array.record L.baire L.pair hr' hs
  obtain ⟨g',u',v',hrow'⟩ := L.array.record L.baire L.pair hr' ht
  have hri : samePrefix r r' i := fun a ha => hrr' _ ((hw.member_ordinal hn).1 _ hin _ ha)
  obtain ⟨hf,hx,hz⟩ := hs' _ _ _ _ _ _ _ _ (fun a ha => hri _ (hki _ ha)) hrec hrow
  obtain ⟨hg,_⟩ := ht' _ _ _ _ _ _ _ _
    (fun a ha => hri _ ((hw.member_ordinal hi).1 _ hli _ ha)) hrec' hrow'
  exact ⟨q,r',f',x',z',g',u',v',hq,hd.2 _ _ _ _ hpq hm hmn,hsig,hrow,hrow',hf,hx,hz,hg⟩

theorem groundLabelLit.pull (L : groundLabelLayout w X c P E e T b)
    (hs : belongs s T) (he : belongs e m) {r' f' x' z' : M}
    (hrow : groundLabelRecord w X c P r s f x z)
    (hrow' : groundLabelRecord w X c P r' s f' x' z') (hf : samePrefix f f' m)
    (h : groundLabelLit w X c P e r' s) : groundLabelLit w X c P e r s := by
  obtain ⟨_,_,_,k,hrec,hk⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := hrow'.unique L.omega L.array L.pair hs hrec L.baire
  exact ⟨f,x,z,k,hrow,hk.transfer he hf.symm⟩

theorem groundSignalCluster.active (L : groundLabelLayout w X c P E e T b)
    (hd : groundLabelLevels w Y D)
    (h : groundSignalCluster w X c P E e T b Y D R p r)
    (hs : belongs s T) (hm : belongs m w)
    (hrec : groundLabelRecord w X c P r s f x z) (ha : groundLabelActive e f k) :
    ∃ q r' f' x' z', belongs q Y ∧ atomLookup D p m q ∧
      groundLabelSignal w X c P E e T b R q r' ∧
      groundLabelRecord w X c P r' s f' x' z' ∧ groundLabelActive e f' k ∧
      samePrefix x x' m ∧ samePrefix z z' m := by
  obtain ⟨n,hn,hmn,hen⟩ := L.omega.bound_step hm L.zero
  obtain ⟨q,r',f',x',z',_,_,_,hq,hpq,hsig,hrow,_,hf,hx,hz,_⟩ :=
    h.both L hd hs hs hn hrec hrec
  exact ⟨q,r',f',x',z',hq,hd.2 _ _ _ _ hpq hm hmn,hsig,hrow,ha.transfer hen hf,
    fun i hi => hx _ (hmn _ hi),fun i hi => hz _ (hmn _ hi)⟩

theorem groundSignalCluster.closed (L : groundLabelLayout w X c P E e T b)
    (hd : groundLabelLevels w Y D) (hR : groundLabelTrial w X Y D R)
    (h : groundSignalCluster w X c P E e T b Y D R p r)
    (hp : belongs p Y) (hr : belongs r X) : groundLabelSignal w X c P E e T b R p r := by
  have hw := L.omega
  constructor
  · obtain ⟨f,x,z,hrow⟩ := L.array.record L.baire L.pair hr L.root
    obtain ⟨o,ho,heo⟩ := hw.1.2 _ L.zero
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hsig,hrow',_,hf,_⟩ := h.both L hd L.root L.root ho hrow hrow
    exact hsig.1.pull L L.root ((heo _).mpr (.inr rfl)) hrow hrow' hf
  intro s hs f x z k hrec hact
  obtain ⟨m,hm,hm'⟩ := (L.blocks s).mp hs
  obtain ⟨_,_,_,_,_,_,_,hsig,hrow,ha,hx,hz⟩ := h.active L hd hs hm hrec hact
  obtain ⟨hwd,hk,hsub,_⟩ := hsig.2 _ hs _ _ _ _ hrow ha
  have hx' := hrec.choose_spec.2.2.1
  have hz' := hrec.choose_spec.2.2.2.1
  have hcell := hwd.2.2.2.transfer hm' hx.symm hz.symm
  refine ⟨⟨hx',hz',hR _ hp _ _ hx' hz' ?_,hcell⟩,hk,hsub,?_⟩
  · intro i hi
    obtain ⟨q,r',f',x',z',hq,hpq,hsig,hrow,ha,hx,hz⟩ := h.active L hd hs hi hrec hact
    have hwd' := (hsig.2 _ hs _ _ _ _ hrow ha).1
    exact ⟨q,x',z',hq,hwd'.1,hwd'.2.1,hwd'.2.2.1,hpq,hx,hz⟩
  · intro j hj t hlink
    have ht := hlink.info L.enumeration
    obtain ⟨g,u,v,ht'⟩ := L.array.record L.baire L.pair hr ht
    obtain ⟨i,a,hji,hfa,hat⟩ := hlink
    obtain ⟨_,hi,hi'⟩ := hw.1.2 _ hj
    obtain rfl := hji.unique hi'
    obtain ⟨o,ho,heo⟩ := hw.1.2 _ L.zero
    obtain ⟨n,hn,hon,hin⟩ := hw.bound_step ho hi
    have hen := hon _ ((heo e).mpr (.inr rfl))
    obtain ⟨_,_,f',_,_,_,_,_,_,_,hsig,hrow,hrow',hf,_,_,hg⟩ :=
      h.both L hd hs ht hn hrec ht'
    have hlink' : groundLabelLink E f' j t := ⟨i,a,hji,(hf _ hin _).mp hfa,hat⟩
    obtain ⟨hlit,hjump⟩ := (hsig.2 _ hs _ _ _ _ hrow (hact.transfer hen hf)).2.2.2 j hj t hlink'
    exact ⟨hlit.pull L ht hen ht' hrow' hg,hjump⟩

theorem groundLabelTrial.large (hw : omegaSet w) (hX : groundFunctions X w w)
    (hd : groundLabelLevels w Y D) (hR : groundLabelTrial w X Y D R) :
    ∃ G, groundLabelWitness w X Y D G ∧ ∀ p, belongs p Y →
      (groundLabelLarge w X R p ↔ ∃ r, belongs r X ∧ graphAt G p r) := by
  obtain ⟨c,P,E,e,T,b,L⟩ := ground_label_layout hw hX
  obtain ⟨G,hG⟩ := ground_definable_relation Y X
    (groundLabelSignalF 0 1 2 3 4 5 6 7 8 9 10) ![w,X,c,P,E,e,T,b,R]
    (groundLabelSignal w X c P E e T b R) (fun _ _ =>
      realize_groundLabelSignal _ _ _ _ _ _ _ _ _ _ _ _ _)
  refine ⟨G,?_,?_⟩
  · intro p hp z hz hnear
    refine (hG _ _).mpr ⟨hp,hz,groundSignalCluster.closed L hd hR ?_ hp hz⟩
    intro m hm
    obtain ⟨q,v,hq,hv,hqv,he⟩ := hnear _ hm
    exact ⟨q,v,hq,hv,((hG _ _).mp hqv).2.2,he⟩
  · intro p hp
    rw [L.signal_iff (hR.sectionClosed hd hp)]
    exact ⟨fun ⟨r,hr,hs⟩ => ⟨r,hr,(hG _ _).mpr ⟨hp,hr,hs⟩⟩,
      fun ⟨r,hr,hg⟩ => ⟨r,hr,((hG _ _).mp hg).2.2⟩⟩

end Michael.Internal
