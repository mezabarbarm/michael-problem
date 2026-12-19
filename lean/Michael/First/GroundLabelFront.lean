module

public import Michael.First.GroundBinaryWords

/-!
# Finite insertion requirements and the closed insertion field

A fixed length requirement only examines a finite initial block of each
labelling. Intersecting a rich family with a fixed front preserves richness.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundWordAt (u i s : M) : Prop :=
  ∃ j, isSuccessor i j ∧ groundRestriction s u j

def groundWordAtF (u i s : Fin n) : Code n :=
  exQ (isSuccessorF i.castSucc (Fin.last n) ⊓ groundRestrictionF s.castSucc u.castSucc (Fin.last
    n))

theorem realize_groundWordAt (u i s : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundWordAtF u i s).Realize env vec ↔ groundWordAt (vec u) (vec i) (vec s) := by
  simp only [groundWordAtF, groundWordAt, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_isSuccessor, realize_groundRestriction, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelLower (d a z y i s : M) : Prop :=
  groundLabelBelow z i a i ∨ ∃ k, graphAt d s k ∧ groundLabelBelow z i y k

def groundLabelLowerF (d a z y i s : Fin n) : Code n :=
  groundLabelBelowF z i a i ⊔ exQ (graphAtF d.castSucc s.castSucc (Fin.last n) ⊓ groundLabelBelowF
    z.castSucc i.castSucc y.castSucc (Fin.last n))

theorem realize_groundLabelLower (d a z y i s : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLowerF d a z y i s).Realize env vec ↔ groundLabelLower (vec d) (vec a) (vec z)
      (vec y) (vec i) (vec s) := by
  simp only [groundLabelLowerF, groundLabelLower, exQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_groundLabelBelow,
    realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelFront (d a z N u y : M) : Prop :=
  ∀ i, (∃ x, graphAt u i x) → isSubset N i → ∀ s, groundWordAt u i s → groundLabelLower d a z y i
    s

def groundLabelFrontF (d a z N u y : Fin n) : Code n :=
  allQ (impQ (exQ (graphAtF u.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))) (impQ
    (isSubsetF N.castSucc (Fin.last n)) (allQ (impQ (groundWordAtF u.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) (groundLabelLowerF d.castSucc.castSucc a.castSucc.castSucc
    z.castSucc.castSucc y.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))))

theorem realize_groundLabelFront (d a z N u y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelFrontF d a z N u y).Realize env vec ↔ groundLabelFront (vec d) (vec a) (vec z)
      (vec N) (vec u) (vec y) := by
  simp only [groundLabelFrontF, groundLabelFront, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_graphAt, realize_isSubset,
    realize_groundWordAt, realize_groundLabelLower, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelFrontSet (X d a z N u P : M) : Prop :=
  ∀ y, belongs y P ↔ belongs y X ∧ groundLabelFront d a z N u y

def groundLabelFrontSetF (X d a z N u P : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) P.castSucc) ((belongsF (Fin.last n) X.castSucc ⊓
    groundLabelFrontF d.castSucc a.castSucc z.castSucc N.castSucc u.castSucc (Fin.last n))))

theorem realize_groundLabelFrontSet (X d a z N u P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelFrontSetF X d a z N u P).Realize env vec ↔ groundLabelFrontSet (vec X) (vec d)
      (vec a) (vec z) (vec N) (vec u) (vec P) := by
  simp only [groundLabelFrontSetF, groundLabelFrontSet, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs,
    realize_groundLabelFront, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelInsert (w A d a z N y : M) : Prop :=
  ∀ k, belongs k w → ∃ u, belongs u A ∧ functionOn u k ∧ groundLabelFront d a z N u y

def groundLabelInsertF (w A d a z N y : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (exQ (belongsF (Fin.last (n+1))
    A.castSucc.castSucc ⊓ (functionOnF (Fin.last (n+1)) (Fin.last n).castSucc ⊓ groundLabelFrontF
    d.castSucc.castSucc a.castSucc.castSucc z.castSucc.castSucc N.castSucc.castSucc (Fin.last
    (n+1)) y.castSucc.castSucc))))

theorem realize_groundLabelInsert (w A d a z N y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelInsertF w A d a z N y).Realize env vec ↔ groundLabelInsert (vec w) (vec A) (vec d)
      (vec a) (vec z) (vec N) (vec y) := by
  simp only [groundLabelInsertF, groundLabelInsert, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_functionOn, realize_groundLabelFront, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelInserted (w A d a z N P Q : M) : Prop :=
  ∀ y, belongs y Q ↔ belongs y P ∧ groundLabelInsert w A d a z N y

def groundLabelInsertedF (w A d a z N P Q : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Q.castSucc) ((belongsF (Fin.last n) P.castSucc ⊓
    groundLabelInsertF w.castSucc A.castSucc d.castSucc a.castSucc z.castSucc N.castSucc (Fin.last
    n))))

theorem realize_groundLabelInserted (w A d a z N P Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelInsertedF w A d a z N P Q).Realize env vec ↔ groundLabelInserted (vec w) (vec A)
      (vec d) (vec a) (vec z) (vec N) (vec P) (vec Q) := by
  simp only [groundLabelInsertedF, groundLabelInserted, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs,
    realize_groundLabelInsert, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X P Q V U x y z m N a s t k u i : M}

/-- Membership in P, among labellings in X, depends on the first m digits. -/
def groundLabelFixed (X m P : M) : Prop :=
  isSubset P X ∧ ∀ s, functionOn s m → ∀ x, belongs x P → isSubset s x →
    ∀ y, belongs y X → isSubset s y → belongs y P

theorem groundLabelInserted.subset (hq : groundLabelInserted w A d a z N P Q) :
    isSubset Q P := fun y hy => ((hq y).mp hy).1

variable [M ⊨ ZFC.theory]

theorem ground_label_front_set (X d a z N u : M) :
    ∃! P, groundLabelFrontSet X d a z N u P := by
  obtain ⟨P,hP⟩ := ground_separate X (groundLabelFrontF 0 1 2 3 4 5) ![d,a,z,N,u]
  simp only [realize_groundLabelFront] at hP
  have hp : groundLabelFrontSet X d a z N u P := hP
  exact ⟨P,hp,fun _ h => extensionality fun y => (h y).trans (hp y).symm⟩

theorem ground_label_inserted (w A d a z N P : M) :
    ∃! Q, groundLabelInserted w A d a z N P Q := by
  obtain ⟨Q,hQ⟩ := ground_separate P (groundLabelInsertF 0 1 2 3 4 5 6) ![w,A,d,a,z,N]
  simp only [realize_groundLabelInsert] at hQ
  have hq : groundLabelInserted w A d a z N P Q := hQ
  exact ⟨Q,hq,fun _ h => extensionality fun y => (h y).trans (hq y).symm⟩

theorem groundLabelFixed.closed (h : groundLabelSpace w A d X) (hm : belongs m w)
    (hp : groundLabelFixed X m P) : groundLabelClosed w X P := by
  refine ⟨hp.1,?_⟩
  intro y hy hc
  obtain ⟨s,hs,hr⟩ := groundFiniteSequence.restrict (h.label hy) (h.1.transitive m hm) hm
  obtain ⟨x,hx,hsx⟩ := hc s hs hr.2
  exact hp.2 s hr.1 x hx hsx y hy hr.2

theorem groundLabelFixed.rich (h : groundLabelSpace w A d X) (hm : belongs m w)
    (hv : groundLabelFixed X m V) (hp : groundLabelRich w A d X P)
    (hpx : isSubset P X) (hq : intersectionSet Q P V) : groundLabelRich w A d X Q := by
  rintro v hseq hi s ⟨i,hiw,hsi⟩ ⟨y,hy,hsy⟩ E he
  obtain ⟨hyp,hyv⟩ := (hq _).mp hy
  have hy' := h.label (hpx _ hyp)
  have yf : functionOn y w := ⟨w,hy'⟩
  obtain ⟨b,hb,hib,hmb⟩ := h.1.bound_step hiw hm
  obtain ⟨p,hp',hpy⟩ := groundFiniteSequence.restrict hy' (h.1.transitive b hb) hb
  obtain ⟨q,_,hqy⟩ := groundFiniteSequence.restrict hy' (h.1.transitive m hm) hm
  have hsp := (groundRestriction.nested (show groundRestriction s y i from ⟨⟨w,hsi⟩,hsy⟩)
    hpy yf hib).2
  have hqp := (hqy.nested hpy yf ((h.1.member_ordinal hb).1 m hmb)).2
  obtain ⟨F,hf,_⟩ := ground_label_slice P p
  apply (hp v hseq hi p hp' ⟨y,hyp,hpy.2⟩ F hf).mono
  intro x hx
  obtain ⟨hx,hpx'⟩ := (hf x).mp hx
  exact (he x).mpr ⟨(hq x).mpr ⟨hx,hv.2 q hqy.1 y hyv hqy.2 x (hpx x hx)
    (fun a ha => hpx' a (hqp a ha))⟩,fun a ha => hpx' a (hsp a ha)⟩

theorem groundLabelFront.transfer (h : groundLabelSpace w A d X)
    (hb : groundLabelBound d k m) (hu : functionOn u k) (hk : belongs k w)
    (hy : belongs y X) (hs : functionOn s m)
    (hsx : isSubset s x) (hsy : isSubset s y) (hf : groundLabelFront d a z N u x) :
    groundLabelFront d a z N u y := by
  intro i hi hn t ht
  rcases hf i hi hn t ht with ha | ⟨l,hl,hb'⟩
  · exact .inl ha
  refine .inr ⟨l,hl,?_⟩
  obtain ⟨j,hj,htr⟩ := ht
  obtain ⟨_,hix⟩ := hi
  have hik := hu.domain hix
  have hjk : isSubset j k := by
    intro c hc
    rcases (hj c).mp hc with hc | rfl
    · exact (h.1.member_ordinal hk).1 i hik c hc
    · exact hik
  obtain ⟨r,hr,_⟩ := hs.entry (hb t j l hl htr.1 hjk)
  intro p q hp hq
  have hfy : functionOn y w := ⟨w,h.label hy⟩
  obtain rfl := hfy.single hq (hr.mono hsy)
  exact hb' p q hp (hr.mono hsx)

theorem groundLabelFrontSet.fixed (h : groundLabelSpace w A d X) (hk : belongs k w)
    (hb : groundLabelBound d k m) (hu : functionOn u k)
    (hp : groundLabelFrontSet X d a z N u P) : groundLabelFixed X m P := by
  refine ⟨fun y hy => ((hp _).mp hy).1,?_⟩
  intro s hs x hx hsx y hy hsy
  obtain ⟨_,hf⟩ := (hp _).mp hx
  exact (hp _).mpr ⟨hy,hf.transfer h hb hu hk hy hs hsx hsy⟩

theorem groundLabelFrontSet.restrict (h : groundLabelSpace w A d X)
    (hu : belongs u A) (hf : groundLabelFrontSet X d a z N u V)
    (hc : groundLabelClosed w X P) (hr : groundLabelRich w A d X P)
    (hq : intersectionSet Q P V) : groundLabelClosed w X Q ∧ groundLabelRich w A d X Q := by
  obtain ⟨k,hk,hu⟩ := h.address hu
  obtain ⟨m,hm,hb⟩ := h.bound hk
  have fix := hf.fixed h hk hb hu
  exact ⟨hc.intersection (fix.closed h hm) hq,fix.rich h hm hr hc.1 hq⟩

theorem groundLabelInserted.closed (h : groundLabelSpace w A d X)
    (hp : groundLabelClosed w X P) (hq : groundLabelInserted w A d a z N P Q) :
    groundLabelClosed w X Q := by
  refine ⟨fun y hy => hp.1 y (hq.subset y hy),?_⟩
  intro y hy hc
  apply (hq _).mpr
  constructor
  · apply hp.2 y hy
    intro s hs hsy
    obtain ⟨x,hx,hsx⟩ := hc s hs hsy
    exact ⟨x,hq.subset x hx,hsx⟩
  · intro k hk
    obtain ⟨m,hm,hb⟩ := h.bound hk
    obtain ⟨s,hs,hsy⟩ := groundFiniteSequence.restrict (h.label hy) (h.1.transitive m hm) hm
    obtain ⟨x,hx,hsx⟩ := hc s hs hsy.2
    obtain ⟨_,hx⟩ := (hq x).mp hx
    obtain ⟨u,hu,huf,hf⟩ := hx k hk
    exact ⟨u,hu,huf,hf.transfer h hb huf hk hy hsy.1 hsx hsy.2⟩

end Michael.Internal
