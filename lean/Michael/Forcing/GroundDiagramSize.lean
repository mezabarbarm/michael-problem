module

public import Michael.Forcing.GroundDiagram

/-!
# Constructing and counting internal decision diagrams

The domain of a diagram is included in the product of omega, the
union of the supports of a countable list, and omega. The entire
diagram is a countable subset of a fixed space of size at most K.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R C w B K κ I L β f p q H A D X : M}

def groundListMaster (L R K f q β : M) : Prop :=
  ∀ n p, graphAt f n p → ∀ i, belongs i β → groundActive p i → ∀ r, graphAt R r q →
    ∃ m d k, graphAt f m d ∧ groundCompatible R r d ∧ belongs k K ∧
      groundCoordinateDecision L i p d k

def groundDiagramSpace (w β K H : M) : Prop :=
  ∃ D V, groundProduct D w β ∧ groundProduct V D w ∧ groundProduct H V K

def groundCellChoice (L K f u k : M) : Prop :=
  belongs k K ∧ ∃ n i m p d, groundTriple u n i m ∧ graphAt f n p ∧ graphAt f m d ∧
    groundActive p i ∧ groundCoordinateDecision L i p d k

def groundCellChoiceF (L K f u k : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc
  let a := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let m := (Fin.last (n+2)).castSucc.castSucc
  let p := (Fin.last (n+3)).castSucc
  let d := Fin.last (n+4)
  belongsF k K ⊓ exQ (exQ (exQ (exQ (exQ (groundTripleF (l u) a i m ⊓
    (graphAtF (l f) a p ⊓ (graphAtF (l f) m d ⊓
      (groundActiveF p i ⊓ groundCoordinateDecisionF (l L) i p d (l k)))))))))

theorem realize_groundCellChoice (L K f u k : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundCellChoiceF L K f u k).Realize e v ↔
      groundCellChoice (v L) (v K) (v f) (v u) (v k) := by
  simp only [groundCellChoiceF,groundCellChoice,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundTriple,realize_graphAt,realize_belongs,
    realize_groundActive,realize_groundCoordinateDecision,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundIndexSize.product (h : groundIndexSize K) (ha : embeds A K)
    (hb : embeds B K) (hd : groundProduct D A B) : embeds D K := by
  obtain ⟨E,he,hE⟩ := h.2
  exact (hd.embeds he ha hb).trans hE

theorem functionOn.graph_size (hf : functionOn f A) : embeds f A := by
  obtain ⟨B,hb⟩ := hf
  refine ground_injection f A (exQ (pairCodeF 0 1 2)) (default : Fin 0 → M)
    (fun p x => ∃ y, pairCode p x y) ?_ ?_ ?_ ?_
  · intro p x
    simp only [exQ,BoundedFormula.realize_ex,realize_pairCode]
    rfl
  · intro p hp
    obtain ⟨x,_,y,_,h⟩ := hb.1 _ hp
    exact ⟨x,⟨y,h⟩,fun _ h' => (h'.choose_spec.inj h).1⟩
  · rintro p hp x ⟨_,h⟩
    obtain ⟨_,hx,_,_,h'⟩ := hb.1 _ hp
    exact (h'.inj h).1 ▸ hx
  · rintro p hp q hq x ⟨y,hy⟩ ⟨z,hz⟩
    have hf : functionOn f A := ⟨B,hb⟩
    have eq : y = z := hf.single (show graphAt f x y from ⟨p,hp,hy⟩) ⟨q,hq,hz⟩
    subst z
    exact hy.unique hz

theorem groundIndexSystem.diagram_space (h : groundIndexSystem w B K κ I C)
    (hβ : belongs β κ) : ∃ H, groundDiagramSpace w β K H ∧ embeds H K := by
  obtain ⟨D,hD,_⟩ := ground_product w β
  obtain ⟨V,hV,_⟩ := ground_product D w
  obtain ⟨H,hH,_⟩ := ground_product V K
  have hw := embeds.subset (h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal))
  exact ⟨H,⟨D,V,hD,hV,hH⟩,h.size.product (h.size.product
    (h.size.product hw (h.second.small _ hβ) hD) hw hV) (embeds.refl K) hH⟩

theorem groundHistories.countable_support_union (hh : groundHistories P κ C w)
    (hw : omegaSet w) (hf : functionGraph f w P) :
    ∃ S, embeds S w ∧ ∀ n p, graphAt f n p → ∀ i, groundActive p i → belongs i S := by
  obtain ⟨V,hV,_⟩ := (show functionOn f w from ⟨P,hf⟩).range
  have onto := (show functionOn f w from ⟨P,hf⟩).onto hV
  obtain ⟨Y,G,hG,he⟩ := ground_function V (groundSupportF 2 1 0) ![κ] (by
    intro p _
    simp only [realize_groundSupport]
    exact ground_support p κ)
  simp only [realize_groundSupport] at he
  obtain ⟨S,hS⟩ := ground_union Y
  refine ⟨S,embeds_indexed_union_omega hw onto.reverse (show functionOn G V from ⟨Y,hG.1⟩) ?_ ?_,?_⟩
  · intro p hp U hu
    obtain ⟨n,hn,hnp⟩ := onto.2 p hp
    obtain ⟨W,hW,hw'⟩ := ((hh p).mp (hf.value hn hnp)).2
    exact (show W = U from (ground_support p κ).unique hW ((he p hp U).mp hu)) ▸ hw'
  · intro i hi
    obtain ⟨U,hU,hiU⟩ := (hS i).mp hi
    obtain ⟨p,hp,hpu⟩ := hG.2 U hU
    exact ⟨p,hp,U,hpu,hiU⟩
  · intro n p hp i hi
    have hpV := (hV p).mpr ⟨n,hp⟩
    obtain ⟨U,hU,hpu,_⟩ := hG.1.2 p hpV
    have hp' := hf.value ((show functionOn f w from ⟨P,hf⟩).domain hp) hp
    obtain ⟨x,hx,hn⟩ := hi
    exact (hS i).mpr ⟨U,hU,(((he p hpV U).mp hpu) i).mpr
      ⟨((hh p).mp hp').1.1.domain hx,x,hx,hn⟩⟩

theorem groundListMaster.diagram (hm : groundListMaster L R K f q β)
    (hh : groundHistories P κ C w) (hw : omegaSet w)
    (hf : functionGraph f w P) (hs : groundDiagramSpace w β K H) :
    ∃ E, isSubset E H ∧ embeds E w ∧ groundDiagram L R f q β E := by
  obtain ⟨D,V,hD,hV,hH⟩ := hs
  obtain ⟨X,hX⟩ := ground_separate V (exQ (groundCellChoiceF 0 1 2 3 4)) ![L,K,f]
  have hx (u : M) : belongs u X ↔ belongs u V ∧ ∃ k, groundCellChoice L K f u k := by
    simp only [hX,exQ,BoundedFormula.realize_ex,realize_groundCellChoice]
    rfl
  obtain ⟨E,hE,he⟩ := ground_uniformize X (groundCellChoiceF 0 1 2 3 4) ![L,K,f] (by
    intro u hu
    simp only [realize_groundCellChoice]
    exact ((hx u).mp hu).2)
  simp only [realize_groundCellChoice] at he
  have ff : functionOn f w := ⟨P,hf⟩
  refine ⟨E,?_,hE.graph_size.trans ?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,k,hk,hpair⟩ := (hE.bounded_by (fun u k h => (he u k h).1)).1 a ha
    exact (hH a).mpr ⟨u,((hx u).mp hu).1,k,hk,hpair⟩
  · obtain ⟨S,hs,hs'⟩ := hh.countable_support_union hw hf
    obtain ⟨U,hu,_⟩ := ground_product w S
    obtain ⟨W,hW,_⟩ := ground_product U w
    have hww := embeds.refl w
    apply (hw.indexSize.product (hw.indexSize.product hww hs hu) hww hW).of_subset
    intro u hux
    obtain ⟨_,k,_,n,i,m,p,d,⟨a,ha,hu'⟩,hn,hm,hpi,_⟩ := (hx u).mp hux
    exact (hW u).mpr ⟨a,(hu a).mpr ⟨n,ff.domain hn,i,hs' n p hn i hpi,ha⟩,m,ff.domain hm,hu'⟩
  · intro n p hp i hi
    constructor
    · intro ha r hr
      obtain ⟨m,d,k,hd,hc,hk,hdec⟩ := hm n p hp i hi ha r hr
      obtain ⟨a,ha'⟩ := pairCode_exists n i
      obtain ⟨u,hu⟩ := pairCode_exists a m
      have htr : groundTriple u n i m := ⟨a,ha',hu⟩
      have huv := (hV u).mpr ⟨a,(hD a).mpr ⟨n,ff.domain hp,i,hi,ha'⟩,m,ff.domain hd,hu⟩
      have hux := (hx u).mpr ⟨huv,k,hk,n,i,m,p,d,htr,hp,hd,ha,hdec⟩
      obtain ⟨b,hb,_⟩ := hE.entry hux
      exact ⟨m,d,b,hd,hc,u,htr,hb⟩
    · rintro m d k hd ⟨u,htr,huk⟩
      obtain ⟨_,_,_,_,_,_,htr',hp',hd',h⟩ := he u k huk
      obtain ⟨rfl,rfl,rfl⟩ := htr.inj htr'
      obtain rfl := ff.single hp hp'
      obtain rfl := ff.single hd hd'
      exact h

end Michael.Internal
