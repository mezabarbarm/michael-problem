module

public import Michael.First.GroundLabelAnalytic

/-!
# Adjoining a Baire real to a parameter space

A witness above the product can be seen as a closed trial above the
first factor. Projection then combines two Baire witnesses into one.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelProductNear (D b m a : M) : Prop :=
  ∃ p x q y, pairCode b p x ∧ pairCode a q y ∧ atomLookup D p m q ∧ samePrefix x y m

def groundLabelProductNearF (D b m a : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (pairCodeF (l4 b) (l3 (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc ⊓
    (pairCodeF (l4 a) (Fin.last (n+2)).castSucc (Fin.last (n+3)) ⊓ (atomLookupF (l4 D) (l3
    (Fin.last n)) (l4 m) (Fin.last (n+2)).castSucc ⊓ samePrefixF (Fin.last
    (n+1)).castSucc.castSucc (Fin.last (n+3)) (l4 m)))))))

theorem realize_groundLabelProductNear (D b m a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelProductNearF D b m a).Realize env vec ↔ groundLabelProductNear (vec D) (vec b)
      (vec m) (vec a) := by
  simp only [groundLabelProductNearF, groundLabelProductNear, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_atomLookup, realize_samePrefix,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSection (G p x z : M) : Prop :=
  ∃ b, pairCode b p x ∧ graphAt G b z

def groundLabelSectionF (G p x z : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) p.castSucc x.castSucc ⊓ graphAtF G.castSucc (Fin.last n) z.castSucc)

theorem realize_groundLabelSection (G p x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSectionF G p x z).Realize env vec ↔ groundLabelSection (vec G) (vec p) (vec x)
      (vec z) := by
  simp only [groundLabelSectionF, groundLabelSection, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelProjected (X P R p r : M) : Prop :=
  ∃ x z, belongs x X ∧ belongs z X ∧ atomLookup P r x z ∧ atomLookup R p x z

def groundLabelProjectedF (X P R p r : Fin n) : Code n :=
  exQ (exQ (belongsF (Fin.last n).castSucc X.castSucc.castSucc ⊓ (belongsF (Fin.last (n+1))
    X.castSucc.castSucc ⊓ (atomLookupF P.castSucc.castSucc r.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1)) ⊓ atomLookupF R.castSucc.castSucc p.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))))))

theorem realize_groundLabelProjected (X P R p r : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelProjectedF X P R p r).Realize env vec ↔ groundLabelProjected (vec X) (vec P) (vec
      R) (vec p) (vec r) := by
  simp only [groundLabelProjectedF, groundLabelProjected, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_atomLookup, Fin.snoc_last,
    Fin.snoc_castSucc]

structure groundLabelProduct (w Y D X Z H : M) : Prop where
  product : groundProduct Z Y X
  levels : groundLabelLevels w Z H
  near : ∀ b a p x q y m, belongs b Z → belongs a Z → pairCode b p x → pairCode a q y →
    belongs m w → (atomLookup H b m a ↔ atomLookup D p m q ∧ samePrefix x y m)

variable [M ⊨ ZFC.theory] {w X Y D Z H R G P p q x z r b : M}

theorem ground_label_product (hd : groundLabelLevels w Y D) (X : M) :
    ∃ Z H, groundLabelProduct w Y D X Z H := by
  obtain ⟨Z,hZ,_⟩ := ground_product Y X
  let φ : Code 3 := exQ (exQ (pairCodeF 2 3 4 ⊓ groundLabelProductNearF 0 1 3 4))
  obtain ⟨H,hH⟩ := ground_definable_ternary Z w Z φ ![D] (groundLabelProductNear D) (by
    intro a b
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_groundLabelProductNear]
    rfl)
  refine ⟨Z,H,hZ,⟨?_,?_⟩,?_⟩
  · intro b hb m hm
    obtain ⟨p,hp,x,_,hpx⟩ := (hZ b).mp hb
    exact (hH _ _ _).mpr
      ⟨hb,hm,hb,p,x,p,x,hpx,hpx,hd.1 _ hp _ hm,.refl _ _⟩
  · intro b a m n hn hm hmn
    obtain ⟨hb,_,ha,p,x,q,y,hb',ha',hpq,hxy⟩ := (hH _ _ _).mp hn
    exact (hH _ _ _).mpr ⟨hb,hm,ha,p,x,q,y,hb',ha',hd.2 _ _ _ _ hpq hm hmn,
      fun i hi => hxy i (hmn i hi)⟩
  · intro b a p x q y m hb ha hb' ha' hm
    refine (hH b m a).trans ⟨?_,fun h => ⟨hb,hm,ha,p,x,q,y,hb',ha',h⟩⟩
    rintro ⟨_,_,_,_,_,_,_,hb'',ha'',h⟩
    obtain ⟨rfl,rfl⟩ := hb'.inj hb''
    obtain ⟨rfl,rfl⟩ := ha'.inj ha''
    exact h

theorem groundLabelProduct.info (h : groundLabelProduct w Y D X Z H)
    (hb : belongs b Z) (hpx : pairCode b p x) : belongs p Y ∧ belongs x X := by
  obtain ⟨_,hp,_,hx,hpx'⟩ := (h.product _).mp hb
  obtain ⟨rfl,rfl⟩ := hpx.inj hpx'
  exact ⟨hp,hx⟩

theorem groundLabelWitness.uncurry (h : groundLabelProduct w Y D X Z H)
    (hg : groundLabelWitness w X Z H G) :
    ∃ R, groundLabelTrial w X Y D R ∧
      ∀ p x z, belongs p Y → belongs x X → belongs z X →
        (atomLookup R p x z ↔ groundLabelSection G p x z) := by
  let φ : Code 3 := exQ (exQ (pairCodeF 2 3 4 ⊓ groundLabelSectionF 0 1 3 4))
  obtain ⟨R,hR⟩ := ground_definable_ternary Y X X φ ![G] (groundLabelSection G) (by
    intro p b
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_groundLabelSection]
    rfl)
  refine ⟨R,?_,fun p x z hp hx hz =>
    ⟨fun h => ((hR _ _ _).mp h).2.2.2,fun h => (hR _ _ _).mpr ⟨hp,hx,hz,h⟩⟩⟩
  intro p hp x z hx hz hnear
  obtain ⟨b,hb⟩ := pairCode_exists p x
  have hbZ := (h.product _).mpr ⟨p,hp,x,hx,hb⟩
  refine (hR _ _ _).mpr ⟨hp,hx,hz,b,hb,hg _ hbZ _ hz ?_⟩
  intro m hm
  obtain ⟨q,u,v,hq,hu,hv,hr,hpq,hxu,hzv⟩ := hnear _ hm
  obtain ⟨_,_,_,a,ha,hav⟩ := (hR _ _ _).mp hr
  have haZ := (h.product _).mpr ⟨q,hq,u,hu,ha⟩
  exact ⟨a,v,haZ,hv,hav,(h.near _ _ _ _ _ _ _ hbZ haZ hb ha hm).mpr ⟨hpq,hxu⟩,hzv⟩

theorem groundLabelTrial.project (hw : omegaSet w) (hX : groundFunctions X w w)
    (hd : groundLabelLevels w Y D) (h : groundLabelTrial w X Y D R) :
    ∃ G, groundLabelWitness w X Y D G ∧ ∀ p, belongs p Y →
      ((∃ x z, belongs x X ∧ belongs z X ∧ atomLookup R p x z) ↔
      ∃ r, belongs r X ∧ graphAt G p r) := by
  obtain ⟨P,hP⟩ := ground_baire_pair hw hX
  obtain ⟨G,hG⟩ := ground_definable_relation Y X (groundLabelProjectedF 0 1 2 3 4)
    ![X,P,R] (groundLabelProjected X P R) (fun _ _ => realize_groundLabelProjected _ _ _ _ _ _ _)
  refine ⟨G,?_,?_⟩
  · intro p hp r hr hnear
    obtain ⟨x,z,hx,hz,hr'⟩ := hP.read _ hr
    refine (hG _ _).mpr ⟨hp,hr,x,z,hx,hz,hr',h p hp x z hx hz ?_⟩
    intro m hm
    obtain ⟨k,hk,hmod⟩ := hP.modulus m hm
    obtain ⟨n,hn,hmn,hkn⟩ := hw.bound_step hm hk
    obtain ⟨q,r',hq,_,hq',hpq,hrr⟩ := hnear _ hn
    obtain ⟨_,_,u,v,hu,hv,huv,hquv⟩ := (hG _ _).mp hq'
    exact ⟨q,u,v,hq,hu,hv,hquv,hd.2 _ _ _ _ hpq hm hmn,hmod _ _ _ _ _ _
      (fun i hi => hrr _ ((hw.member_ordinal hn).1 _ hkn _ hi)) hr' huv⟩
  · intro p hp
    constructor
    · rintro ⟨x,z,hx,hz,ht⟩
      obtain ⟨r,hr,hr'⟩ := hP.write _ _ hx hz
      exact ⟨r,hr,(hG _ _).mpr ⟨hp,hr,x,z,hx,hz,hr',ht⟩⟩
    · rintro ⟨_,_,hg⟩
      obtain ⟨_,_,x,z,hx,hz,_,hr⟩ := (hG _ _).mp hg
      exact ⟨x,z,hx,hz,hr⟩

theorem groundLabelWitness.project (hw : omegaSet w) (hX : groundFunctions X w w)
    (hd : groundLabelLevels w Y D) (h : groundLabelProduct w Y D X Z H)
    (hg : groundLabelWitness w X Z H G) :
    ∃ F, groundLabelWitness w X Y D F ∧ ∀ p, belongs p Y →
      ((∃ x z, belongs x X ∧ belongs z X ∧ groundLabelSection G p x z) ↔
      ∃ r, belongs r X ∧ graphAt F p r) := by
  obtain ⟨R,hR,hr⟩ := hg.uncurry h
  obtain ⟨F,hF,he⟩ := hR.project hw hX hd
  refine ⟨F,hF,fun p hp => Iff.trans ?_ (he p hp)⟩
  exact ⟨fun ⟨x,z,hx,hz,hs⟩ => ⟨x,z,hx,hz,(hr _ _ _ hp hx hz).mpr hs⟩,
    fun ⟨x,z,hx,hz,hs⟩ => ⟨x,z,hx,hz,(hr _ _ _ hp hx hz).mp hs⟩⟩

end Michael.Internal
