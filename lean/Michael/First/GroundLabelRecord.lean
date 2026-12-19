module

public import Michael.First.GroundLabelLimitPair

/-!
# A Baire code for the data attached to each block

A row stores a control sequence and a sample pair. Agreement of codes
through a sufficiently long prefix fixes any prescribed prefix of all
three entries in the given row.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelTriple (X P r f x z : M) : Prop :=
  belongs f X ∧ belongs x X ∧ belongs z X ∧ ∃ v, belongs v X ∧ atomLookup P r f v ∧ atomLookup P v
    x z

def groundLabelTripleF (X P r f x z : Fin n) : Code n :=
  belongsF f X ⊓ (belongsF x X ⊓ (belongsF z X ⊓ exQ (belongsF (Fin.last n) X.castSucc ⊓
    (atomLookupF P.castSucc r.castSucc f.castSucc (Fin.last n) ⊓ atomLookupF P.castSucc (Fin.last
    n) x.castSucc z.castSucc))))

theorem realize_groundLabelTriple (X P r f x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTripleF X P r f x z).Realize env vec ↔ groundLabelTriple (vec X) (vec P) (vec r)
      (vec f) (vec x) (vec z) := by
  simp only [groundLabelTripleF, groundLabelTriple, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_belongs, realize_atomLookup, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelRecord (w X c P r b f x z : M) : Prop :=
  ∃ u, groundArrayRow w c b r u ∧ groundLabelTriple X P u f x z

def groundLabelRecordF (w X c P r b f x z : Fin n) : Code n :=
  exQ (groundArrayRowF w.castSucc c.castSucc b.castSucc r.castSucc (Fin.last n) ⊓
    groundLabelTripleF X.castSucc P.castSucc (Fin.last n) f.castSucc x.castSucc z.castSucc)

theorem realize_groundLabelRecord (w X c P r b f x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRecordF w X c P r b f x z).Realize env vec ↔ groundLabelRecord (vec w) (vec X)
      (vec c) (vec P) (vec r) (vec b) (vec f) (vec x) (vec z) := by
  simp only [groundLabelRecordF, groundLabelRecord, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundArrayRow, realize_groundLabelTriple, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelActive (e f k : M) : Prop :=
  ∃ a, graphAt f e a ∧ isSuccessor k a

def groundLabelActiveF (e f k : Fin n) : Code n :=
  exQ (graphAtF f.castSucc e.castSucc (Fin.last n) ⊓ isSuccessorF k.castSucc (Fin.last n))

theorem realize_groundLabelActive (e f k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelActiveF e f k).Realize env vec ↔ groundLabelActive (vec e) (vec f) (vec k) := by
  simp only [groundLabelActiveF, groundLabelActive, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, realize_isSuccessor, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelLink (E f j b : M) : Prop :=
  ∃ i a, isSuccessor j i ∧ graphAt f i a ∧ graphAt E a b

def groundLabelLinkF (E f j b : Fin n) : Code n :=
  exQ (exQ (isSuccessorF j.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF f.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1)) ⊓ graphAtF E.castSucc.castSucc (Fin.last (n+1))
    b.castSucc.castSucc)))

theorem realize_groundLabelLink (E f j b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLinkF E f j b).Realize env vec ↔ groundLabelLink (vec E) (vec f) (vec j) (vec b)
      := by
  simp only [groundLabelLinkF, groundLabelLink, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_isSuccessor, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X c P T r b f x z e o m k j E a : M}

omit [M ⊨ ZFC.theory] in
theorem groundBairePair.triple (hp : groundBairePair w X P) (hr : belongs r X) :
    ∃ f x z, groundLabelTriple X P r f x z := by
  obtain ⟨f,v,hf,hv,h⟩ := hp.read _ hr
  obtain ⟨x,z,hx,hz,h'⟩ := hp.read _ hv
  exact ⟨f,x,z,hf,hx,hz,v,hv,h,h'⟩

omit [M ⊨ ZFC.theory] in
theorem groundBairePair.pack (hp : groundBairePair w X P)
    (hf : belongs f X) (hx : belongs x X) (hz : belongs z X) :
    ∃ r, belongs r X ∧ groundLabelTriple X P r f x z := by
  obtain ⟨v,hv,h⟩ := hp.write _ _ hx hz
  obtain ⟨r,hr,h'⟩ := hp.write _ _ hf hv
  exact ⟨r,hr,hf,hx,hz,v,hv,h',h⟩

theorem groundArray.record (hc : groundArray w T c) (hX : groundFunctions X w w)
    (hp : groundBairePair w X P) (hr : belongs r X) (hb : belongs b T) :
    ∃ f x z, groundLabelRecord w X c P r b f x z := by
  obtain ⟨u,hu,_⟩ := hc.read hb ((hX r).mp hr)
  obtain ⟨f,x,z,h⟩ := hp.triple ((hX u).mpr hu.1)
  exact ⟨f,x,z,u,hu,h⟩

theorem groundBairePair.triple_modulus (hw : omegaSet w) (hp : groundBairePair w X P)
    (hm : belongs m w) :
    ∃ k, belongs k w ∧ ∀ r r' f x z f' x' z', samePrefix r r' k →
      groundLabelTriple X P r f x z → groundLabelTriple X P r' f' x' z' →
      samePrefix f f' m ∧ samePrefix x x' m ∧ samePrefix z z' m := by
  obtain ⟨l,hl,hl'⟩ := hp.modulus m hm
  obtain ⟨n,hn,hmn,hln⟩ := hw.bound_step hm hl
  obtain ⟨k,hk,hk'⟩ := hp.modulus n hn
  refine ⟨k,hk,?_⟩
  rintro r r' f x z f' x' z' he ⟨_,_,_,v,_,hv,hxz⟩ ⟨_,_,_,v',_,hv',hxz'⟩
  obtain ⟨hf,hu⟩ := hk' _ _ _ _ _ _ he hv hv'
  exact ⟨fun i hi => hf _ (hmn i hi),hl' _ _ _ _ _ _
    (fun i hi => hu _ ((hw.member_ordinal hn).1 l hln i hi)) hxz hxz'⟩

theorem groundArray.record_modulus (hw : omegaSet w) (hc : groundArray w T c)
    (hp : groundBairePair w X P) (hb : belongs b T) (hm : belongs m w) :
    ∃ k, belongs k w ∧ ∀ r r' f x z f' x' z', samePrefix r r' k →
      groundLabelRecord w X c P r b f x z → groundLabelRecord w X c P r' b f' x' z' →
      samePrefix f f' m ∧ samePrefix x x' m ∧ samePrefix z z' m := by
  obtain ⟨l,hl,hl'⟩ := hp.triple_modulus hw hm
  obtain ⟨k,hk,hk'⟩ := hc.modulus hw hb hl
  refine ⟨k,hk,?_⟩
  rintro r r' f x z f' x' z' he ⟨u,hu,ht⟩ ⟨u',hu',ht'⟩
  exact hl' _ _ _ _ _ _ _ _ (hk' _ _ _ _ he hu hu') ht ht'

theorem groundLabelRecord.same (hw : omegaSet w) (hc : groundArray w T c)
    (hp : groundBairePair w X P) (hb : belongs b T)
    {f' x' z' : M} (h : groundLabelRecord w X c P r b f x z)
    (h' : groundLabelRecord w X c P r b f' x' z') (hm : belongs m w) :
    samePrefix f f' m ∧ samePrefix x x' m ∧ samePrefix z z' m := by
  obtain ⟨k,_,hk⟩ := hc.record_modulus hw hp hb hm
  exact hk _ _ _ _ _ _ _ _ (.refl _ _) h h'

theorem groundLabelRecord.unique (hw : omegaSet w) (hc : groundArray w T c)
    (hp : groundBairePair w X P) (hb : belongs b T)
    {f' x' z' : M} (h : groundLabelRecord w X c P r b f x z)
    (h' : groundLabelRecord w X c P r b f' x' z') (hX : groundFunctions X w w) :
    f = f' ∧ x = x' ∧ z = z' := by
  have aux {u v : M} (hu : belongs u X) (hv : belongs v X)
      (he : ∀ m, belongs m w → samePrefix u v m) : u = v := by
    apply (show functionOn u w from ⟨w,(hX u).mp hu⟩).ext ⟨w,(hX v).mp hv⟩
    intro i hi a
    obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
    exact he j hj i ((hij _).mpr (.inr rfl)) a
  have he := fun m (hm : belongs m w) => h.same hw hc hp hb h' hm
  obtain ⟨_,_,hf,hx,hz,_⟩ := h
  obtain ⟨_,_,hf',hx',hz',_⟩ := h'
  exact ⟨aux hf hf' (fun _ hm => (he _ hm).1),aux hx hx' (fun _ hm => (he _ hm).2.1),
    aux hz hz' (fun _ hm => (he _ hm).2.2)⟩

theorem groundLabelActive.unique (hw : omegaSet w) (hf : functionGraph f w w)
    (he : belongs e w) {l : M} (h : groundLabelActive e f k)
    (h' : groundLabelActive e f l) : k = l := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨_,hb,hb'⟩ := h'
  obtain rfl := hf.single he ha hb
  have haw := hf.value he ha
  exact ha'.injective (hw.member_ordinal (hw.transitive _ haw _ ((ha' k).mpr (.inr rfl))))
    (hw.member_ordinal (hw.transitive _ haw _ ((hb' l).mpr (.inr rfl)))) hb'

omit [M ⊨ ZFC.theory] in
theorem groundLabelLink.read (hw : omegaSet w) (hf : functionGraph f w w)
    (hE : surjectiveGraph E w T) (hj : belongs j w) : ∃ b, groundLabelLink E f j b := by
  obtain ⟨i,hi,hs⟩ := hw.1.2 j hj
  obtain ⟨a,ha,ha',_⟩ := hf.2 i hi
  obtain ⟨b,_,hb,_⟩ := hE.1.2 a ha
  exact ⟨b,i,a,hs,ha',hb⟩

theorem groundLabelLink.info (hE : surjectiveGraph E w T) (h : groundLabelLink E f j b) :
    belongs b T := by
  obtain ⟨_,_,_,_,ha⟩ := h
  exact hE.1.value (functionOn.domain (f := E) (A := w) ⟨T,hE.1⟩ ha) ha

theorem groundLabelLink.unique (hf : functionGraph f w w)
    (hE : surjectiveGraph E w T) {b' : M}
    (h : groundLabelLink E f j b) (h' : groundLabelLink E f j b') : b = b' := by
  obtain ⟨i,a,hi,ha,hb⟩ := h
  obtain ⟨_,_,hi',ha',hb'⟩ := h'
  obtain rfl := hi.unique hi'
  obtain rfl := (show functionOn f w from ⟨w,hf⟩).single ha ha'
  exact (show functionOn E w from ⟨T,hE.1⟩).single hb hb'

end Michael.Internal
