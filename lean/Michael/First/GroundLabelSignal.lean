module

public import Michael.First.GroundLabelRecord

/-!
# Writing a splitting certificate as a real

The zeroth digit is zero at unused blocks and one plus the splitting
index at active blocks. Subsequent digits identify the children by
an enumeration of all finite blocks.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelKey (w X U E b k j a : M) : Prop :=
  belongs a w ∧ ∃ t, graphAt E a t ∧ belongs t U ∧ groundLabelJump w X b t k j

def groundLabelKeyF (w X U E b k j a : Fin n) : Code n :=
  belongsF a w ⊓ exQ (graphAtF E.castSucc a.castSucc (Fin.last n) ⊓ (belongsF (Fin.last n)
    U.castSucc ⊓ groundLabelJumpF w.castSucc X.castSucc b.castSucc (Fin.last n) k.castSucc
    j.castSucc))

theorem realize_groundLabelKey (w X U E b k j a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelKeyF w X U E b k j a).Realize env vec ↔ groundLabelKey (vec w) (vec X) (vec U)
      (vec E) (vec b) (vec k) (vec j) (vec a) := by
  simp only [groundLabelKeyF, groundLabelKey, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_belongs, realize_graphAt, realize_groundLabelJump,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRegister (w X U E b k o i a : M) : Prop :=
  (isEmptySet i ∧ a = o) ∨ ∃ j, isSuccessor j i ∧ groundLabelKey w X U E b k j a

def groundLabelRegisterF (w X U E b k o i a : Fin n) : Code n :=
  (isEmptySetF i ⊓ sameF a o) ⊔ exQ (isSuccessorF (Fin.last n) i.castSucc ⊓ groundLabelKeyF
    w.castSucc X.castSucc U.castSucc E.castSucc b.castSucc k.castSucc (Fin.last n) a.castSucc)

theorem realize_groundLabelRegister (w X U E b k o i a : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRegisterF w X U E b k o i a).Realize env vec ↔ groundLabelRegister (vec w) (vec X)
      (vec U) (vec E) (vec b) (vec k) (vec o) (vec i) (vec a) := by
  simp only [groundLabelRegisterF, groundLabelRegister, exQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_isEmptySet, realize_same,
    realize_isSuccessor, realize_groundLabelKey, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRules (w X U E R p b f x z k : M) : Prop :=
  groundLabelWidens X R p b x z ∧ belongs k w ∧ (∀ m, groundLabelBlock w b m → isSubset m k) ∧ ∀
    j, belongs j w → ∀ t, groundLabelLink E f j t → belongs t U ∧ groundLabelJump w X b t k j

def groundLabelRulesF (w X U E R p b f x z k : Fin n) : Code n :=
  groundLabelWidensF X R p b x z ⊓ (belongsF k w ⊓ (allQ (impQ (groundLabelBlockF w.castSucc
    b.castSucc (Fin.last n)) (isSubsetF (Fin.last n) k.castSucc)) ⊓ allQ (impQ (belongsF (Fin.last
    n) w.castSucc) (allQ (impQ (groundLabelLinkF E.castSucc.castSucc f.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) ((belongsF (Fin.last (n+1)) U.castSucc.castSucc ⊓
    groundLabelJumpF w.castSucc.castSucc X.castSucc.castSucc b.castSucc.castSucc (Fin.last (n+1))
    k.castSucc.castSucc (Fin.last n).castSucc)))))))

theorem realize_groundLabelRules (w X U E R p b f x z k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRulesF w X U E R p b f x z k).Realize env vec ↔ groundLabelRules (vec w) (vec X)
      (vec U) (vec E) (vec R) (vec p) (vec b) (vec f) (vec x) (vec z) (vec k) := by
  simp only [groundLabelRulesF, groundLabelRules, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelWidens,
    realize_belongs, realize_groundLabelBlock, realize_isSubset, realize_groundLabelLink,
    realize_groundLabelJump, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelWrite (w X P E R p e U b u : M) : Prop :=
  ∃ f x z, groundLabelTriple X P u f x z ∧ (belongs b U ↔ ∃ k, groundLabelActive e f k) ∧ ∀ k,
    groundLabelActive e f k → groundLabelRules w X U E R p b f x z k

def groundLabelWriteF (w X P E R p e U b u : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (groundLabelTripleF (l3 X) (l3 P) (l3 u) (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc (Fin.last (n+2)) ⊓ (iffQ (belongsF (l3 b) (l3 U)) (exQ (groundLabelActiveF (l4
    e) (l3 (Fin.last n)) (Fin.last (n+3)))) ⊓ allQ (impQ (groundLabelActiveF (l4 e) (l3 (Fin.last
    n)) (Fin.last (n+3))) (groundLabelRulesF (l4 w) (l4 X) (l4 U) (l4 E) (l4 R) (l4 p) (l4 b) (l3
    (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last
    (n+3))))))))

theorem realize_groundLabelWrite (w X P E R p e U b u : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWriteF w X P E R p e U b u).Realize env vec ↔ groundLabelWrite (vec w) (vec X)
      (vec P) (vec E) (vec R) (vec p) (vec e) (vec U) (vec b) (vec u) := by
  simp only [groundLabelWriteF, groundLabelWrite, exQ, iffQ, allQ, impQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelTriple,
    realize_belongs, realize_groundLabelActive, realize_groundLabelRules, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelLit (w X c P e r b : M) : Prop :=
  ∃ f x z k, groundLabelRecord w X c P r b f x z ∧ groundLabelActive e f k

def groundLabelLitF (w X c P e r b : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (groundLabelRecordF (l4 w) (l4 X) (l4 c) (l4 P) (l4 r) (l4 b) (l3 (Fin.last
    n)) (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc ⊓ groundLabelActiveF (l4 e)
    (l3 (Fin.last n)) (Fin.last (n+3))))))

theorem realize_groundLabelLit (w X c P e r b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLitF w X c P e r b).Realize env vec ↔ groundLabelLit (vec w) (vec X) (vec c) (vec
      P) (vec e) (vec r) (vec b) := by
  simp only [groundLabelLitF, groundLabelLit, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelRecord, realize_groundLabelActive,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSignal (w X c P E e T b R p r : M) : Prop :=
  groundLabelLit w X c P e r b ∧ ∀ s, belongs s T → ∀ f x z k, groundLabelRecord w X c P r s f x z
    → groundLabelActive e f k → groundLabelWidens X R p s x z ∧ belongs k w ∧ (∀ m,
    groundLabelBlock w s m → isSubset m k) ∧ ∀ j, belongs j w → ∀ t, groundLabelLink E f j t →
    groundLabelLit w X c P e r t ∧ groundLabelJump w X s t k j

def groundLabelSignalF (w X c P E e T b R p r : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  groundLabelLitF w X c P e r b ⊓ allQ (impQ (belongsF (Fin.last n) T.castSucc) (allQ (allQ (allQ
    (allQ (impQ (groundLabelRecordF (l5 w) (l5 X) (l5 c) (l5 P) (l5 r) (l4 (Fin.last n)) (l3
    (Fin.last (n+1))) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc) (impQ
    (groundLabelActiveF (l5 e) (l3 (Fin.last (n+1))) (Fin.last (n+4))) ((groundLabelWidensF (l5 X)
    (l5 R) (l5 p) (l4 (Fin.last n)) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc ⊓
    (belongsF (Fin.last (n+4)) (l5 w) ⊓ (allQ (impQ (groundLabelBlockF (l6 w) (l5 (Fin.last n))
    (Fin.last (n+5))) (isSubsetF (Fin.last (n+5)) (Fin.last (n+4)).castSucc)) ⊓ allQ (impQ
    (belongsF (Fin.last (n+5)) (l6 w)) (allQ (impQ (groundLabelLinkF (l7 E) (l5 (Fin.last (n+1)))
    (Fin.last (n+5)).castSucc (Fin.last (n+6))) ((groundLabelLitF (l7 w) (l7 X) (l7 c) (l7 P) (l7
    e) (l7 r) (Fin.last (n+6)) ⊓ groundLabelJumpF (l7 w) (l7 X) (l6 (Fin.last n)) (Fin.last (n+6))
    (Fin.last (n+4)).castSucc.castSucc (Fin.last (n+5)).castSucc))))))))))))))))

theorem realize_groundLabelSignal (w X c P E e T b R p r : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSignalF w X c P E e T b R p r).Realize env vec ↔ groundLabelSignal (vec w) (vec X)
      (vec c) (vec P) (vec E) (vec e) (vec T) (vec b) (vec R) (vec p) (vec r) := by
  simp only [groundLabelSignalF, groundLabelSignal, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelLit,
    realize_belongs, realize_groundLabelRecord, realize_groundLabelActive,
    realize_groundLabelWidens, realize_groundLabelBlock, realize_isSubset,
    realize_groundLabelLink, realize_groundLabelJump, Fin.snoc_last, Fin.snoc_castSucc]

structure groundLabelLayout (w X c P E e T b : M) : Prop where
  omega : omegaSet w
  baire : groundFunctions X w w
  blocks : groundLabelBlocks w T
  array : groundArray w T c
  pair : groundBairePair w X P
  enumeration : surjectiveGraph E w T
  zero : belongs e w
  empty : isEmptySet e
  root : belongs b T
  universal : ∀ x z, groundLabelCell b x z

variable [M ⊨ ZFC.theory] {w X c P E e T b R p r s U f x z k m j o a : M}

theorem ground_label_layout (hw : omegaSet w) (hX : groundFunctions X w w) :
    ∃ c P E e T b, groundLabelLayout w X c P E e T b := by
  obtain ⟨T,hT⟩ := ground_label_blocks hw
  obtain ⟨b,hb,hb'⟩ := hT.root hw
  obtain ⟨c,hc⟩ := ground_array hw (hT.countable hw)
  obtain ⟨P,hP⟩ := ground_baire_pair hw hX
  obtain ⟨E,hE⟩ := (hT.countable hw).surjection hb
  obtain ⟨e,he,he'⟩ := hw.1.1
  exact ⟨c,P,E,e,T,b,hw,hX,hT,hc,hP,hE,he,he',hb,hb'⟩

theorem groundLabelCertificate.register (L : groundLabelLayout w X c P E e T b)
    (h : groundLabelCertificate w X R p T U) (hs : belongs s U) :
    ∃ u, belongs u X ∧ groundLabelWrite w X P E R p e U s u := by
  have hw := L.omega
  obtain ⟨m,_,hm⟩ := (L.blocks _).mp (h.1 _ hs)
  obtain ⟨⟨x,z,hxz⟩,hsplit⟩ := h.2.2 s hs
  obtain ⟨k,hk,hmk,hlinks⟩ := hsplit m hm
  obtain ⟨o,ho,hko⟩ := hw.1.2 k hk
  obtain ⟨f,hf,he⟩ := ground_uniformize w
    (groundLabelRegisterF 0 1 2 3 4 5 6 7 8) ![w,X,U,E,s,k,o] (by
      intro i hi
      simp only [realize_groundLabelRegister]
      rcases hw.zero_or_successor hi with hi0 | ⟨j,hj,hji⟩
      · exact ⟨o,.inl ⟨hi0,rfl⟩⟩
      obtain ⟨t,ht,hjump⟩ := hlinks j hj
      obtain ⟨a,ha,ha'⟩ := L.enumeration.2 t (h.1 _ ht)
      exact ⟨a,.inr ⟨j,hji,ha,t,ha',ht,hjump⟩⟩)
  simp only [realize_groundLabelRegister] at he
  change ∀ i a, graphAt f i a → groundLabelRegister w X U E s k o i a at he
  have hf' : functionGraph f w w := hf.bounded_by (by
    intro i a ha
    rcases he i a ha with ⟨_,rfl⟩ | ⟨_,_,ha',_⟩
    · exact ho
    · exact ha')
  have hact : groundLabelActive e f k := by
    obtain ⟨a,ha,_⟩ := hf.entry L.zero
    rcases he _ _ ha with ⟨_,rfl⟩ | ⟨j,hj,_⟩
    · exact ⟨a,ha,hko⟩
    · exact (L.empty j ((hj j).mpr (.inr rfl))).elim
  obtain ⟨u,hu,hu'⟩ := L.pair.pack ((L.baire _).mpr hf') hxz.1 hxz.2.1
  refine ⟨u,hu,f,x,z,hu',⟨fun _ => ⟨k,hact⟩,fun _ => hs⟩,?_⟩
  intro k' hk'
  obtain rfl := hact.unique hw hf' L.zero hk'
  refine ⟨hxz,hk,fun _ hm' => hm.unique hm' ▸ hmk,?_⟩
  rintro j hj t ⟨i,a,hji,ha,hat⟩
  rcases he _ _ ha with ⟨hi,_⟩ | ⟨l,hli,_,u',hu'',ht,hjump⟩
  · exact (hi j ((hji j).mpr (.inr rfl))).elim
  have hlw := hw.transitive _ (hf.domain ha) l ((hli l).mpr (.inr rfl))
  obtain rfl := hji.injective (hw.member_ordinal hj) (hw.member_ordinal hlw) hli
  obtain rfl := (show functionOn E w from ⟨T,L.enumeration.1⟩).single hat hu''
  exact ⟨ht,hjump⟩

theorem groundLabelLayout.blank (L : groundLabelLayout w X c P E e T b)
    (R p : M) (hs : ¬ belongs s U) :
    ∃ u, belongs u X ∧ groundLabelWrite w X P E R p e U s u := by
  obtain ⟨f,hf,he⟩ := ground_definable_function w w (sameF 2 0) ![e] (fun _ a => a = e)
    (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨e,rfl,fun _ h => h⟩)
    (fun _ _ _ h => h.symm ▸ L.zero)
  have hx := (L.baire _).mpr hf
  obtain ⟨u,hu,hu'⟩ := L.pair.pack hx hx hx
  have hbad (k : M) : ¬ groundLabelActive e f k := by
    rintro ⟨a,ha,hk⟩
    obtain rfl := (he _ L.zero a).mp ha
    exact L.empty k ((hk k).mpr (.inr rfl))
  exact ⟨u,hu,f,f,f,hu',⟨fun h => (hs h).elim,fun ⟨k,h⟩ => (hbad k h).elim⟩,
    fun _ h => (hbad _ h).elim⟩

theorem groundLabelLarge.signal (L : groundLabelLayout w X c P E e T b)
    (h : groundLabelLarge w X R p) :
    ∃ r, belongs r X ∧ groundLabelSignal w X c P E e T b R p r := by
  obtain ⟨U,hb,hU⟩ := h.certificate_at L.omega L.baire L.blocks b L.root L.universal
  obtain ⟨F,hF,hw⟩ := ground_uniformize T
    (belongsF 9 1 ⊓ groundLabelWriteF 0 1 2 3 4 5 6 7 8 9) ![w,X,P,E,R,p,e,U] (by
      intro s _
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelWrite]
      by_cases hs : belongs s U
      · exact hU.register L hs
      · exact L.blank R p hs)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundLabelWrite] at hw
  change ∀ s u, graphAt F s u → belongs u X ∧ groundLabelWrite w X P E R p e U s u at hw
  obtain ⟨r,hr,hread⟩ := L.array.write L.omega L.baire
    (show functionGraph F T X from hF.bounded_by fun _ _ h => (hw _ _ h).1)
  have lit (s : M) (hs : belongs s U) : groundLabelLit w X c P e r s := by
    obtain ⟨u,hu,_⟩ := hF.entry (hU.1 _ hs)
    obtain ⟨f,x,z,ht,he,_⟩ := (hw _ _ hu).2
    obtain ⟨k,hk⟩ := he.mp hs
    exact ⟨f,x,z,k,⟨u,hread _ _ hu,ht⟩,hk⟩
  refine ⟨r,hr,lit _ hb,?_⟩
  intro s hs f x z k hrec hact
  obtain ⟨u,hu,_⟩ := hF.entry hs
  obtain ⟨f',x',z',ht,_,hrule⟩ := (hw _ _ hu).2
  have hrec' : groundLabelRecord w X c P r s f' x' z' := ⟨u,hread _ _ hu,ht⟩
  obtain ⟨rfl,rfl,rfl⟩ := hrec.unique L.omega L.array L.pair hs hrec' L.baire
  obtain ⟨hwd,hk,hm,hj⟩ := hrule _ hact
  refine ⟨hwd,hk,hm,?_⟩
  intro j hjw t ht
  obtain ⟨htu,hjump⟩ := hj _ hjw _ ht
  exact ⟨lit _ htu,hjump⟩

theorem groundLabelSignal.certificate (L : groundLabelLayout w X c P E e T b)
    (h : groundLabelSignal w X c P E e T b R p r) :
    ∃ U, groundLabelCertificate w X R p T U := by
  obtain ⟨U,hU⟩ := ground_separate T (groundLabelLitF 0 1 2 3 4 5 6) ![w,X,c,P,e,r]
  simp only [realize_groundLabelLit] at hU
  change ∀ s, belongs s U ↔ belongs s T ∧ groundLabelLit w X c P e r s at hU
  refine ⟨U,fun _ h' => ((hU _).mp h').1,⟨b,(hU _).mpr ⟨L.root,h.1⟩⟩,?_⟩
  intro s hs
  obtain ⟨hs',f,x,z,k,hrec,hact⟩ := (hU _).mp hs
  obtain ⟨hwid,hk,hm,hjump⟩ := h.2 _ hs' _ _ _ _ hrec hact
  obtain ⟨_,_,hf,_⟩ := hrec
  refine ⟨⟨x,z,hwid⟩,fun m hm' => ⟨k,hk,hm _ hm',?_⟩⟩
  intro j hj
  obtain ⟨t,ht⟩ := groundLabelLink.read L.omega ((L.baire _).mp hf) L.enumeration hj
  obtain ⟨hlit,hj'⟩ := hjump _ hj _ ht
  exact ⟨t,(hU _).mpr ⟨ht.info L.enumeration,hlit⟩,hj'⟩

theorem groundLabelLayout.signal_iff (L : groundLabelLayout w X c P E e T b)
    (hcl : groundLabelSectionClosed w X R p) :
    groundLabelLarge w X R p ↔ ∃ r, belongs r X ∧ groundLabelSignal w X c P E e T b R p r := by
  refine ⟨fun h => h.signal L,?_⟩
  rintro ⟨_,_,hr⟩
  obtain ⟨_,hc⟩ := hr.certificate L
  exact hc.large L.omega L.baire L.blocks hcl

end Michael.Internal
