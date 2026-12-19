module

public import Michael.Ultra.GroundWindows

/-!
# The two-request crossing lemma in the internal model

Choose one representative for each feasible finite window. The
associated requests form a countable set. Choose a second test
eventually above this set, then recover a first test for the second
request from the finite windows.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w b : M}

def groundCrossChoice (w b f q N g : M) : Prop :=
  groundMonPlus w f ∧ groundEventuallyLE b f w ∧ groundMonPlus w q ∧
    belongs N w ∧ functionGraph g w w

def groundCrossChoiceF (w b f q N g : Fin n) : Code n :=
  groundMonPlusF w f ⊓ (groundEventuallyLEF b f w ⊓ (groundMonPlusF w q ⊓
    (belongsF N w ⊓ functionGraphF g w w)))

theorem realize_groundCrossChoice (w b f q N g : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundCrossChoiceF w b f q N g).Realize e v ↔
      groundCrossChoice (v w) (v b) (v f) (v q) (v N) (v g) := by
  simp only [groundCrossChoiceF,groundCrossChoice,BoundedFormula.realize_inf,
    realize_groundMonPlus,realize_groundEventuallyLE,realize_belongs,realize_functionGraph]

def groundCrossSpec (φ : Code (n+4)) (v : Fin n → M) (f q N g : M) : Prop :=
  φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v f) q) N) g)

def groundCrossTrialF (φ : Code (n+4)) : Code (n+4) :=
  let j := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let w := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let b := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let t := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc.castSucc
  let g := (Fin.last (n+3)).castSucc.castSucc.castSucc.castSucc
  let f := (Fin.last (n+4)).castSucc.castSucc.castSucc
  let q := (Fin.last (n+5)).castSucc.castSucc
  let N := (Fin.last (n+6)).castSucc
  let m := Fin.last (n+7)
  exQ (exQ (exQ (exQ (groundCrossChoiceF w b f q N g ⊓
    (groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc j f) q) N) g) ⊓
      (belongsF m w ⊓ (functionGraphF t m w ⊓ groundWindowF m t f q N)))))))

theorem realize_groundCrossTrial (φ : Code (n+4)) (v : Fin n → M) (w b t g : M) :
    groundCrossSpec (groundCrossTrialF φ) v w b t g ↔
      ∃ f q N m, groundCrossChoice w b f q N g ∧ groundCrossSpec φ v f q N g ∧
        belongs m w ∧ functionGraph t m w ∧ groundWindow m t f q N := by
  simp only [groundCrossSpec,groundCrossTrialF,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundCrossChoice,realize_groundReindex,Fin.comp_snoc,
    realize_belongs,realize_functionGraph,realize_groundWindow,Fin.snoc_last,Fin.snoc_castSucc]
  simp only [Function.comp_def,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_countable_windows (hw : omegaSet w) (hb : functionGraph b w w)
    (φ : Code (n+4)) (v : Fin n → M)
    (h : ∀ f, groundMonPlus w f → groundEventuallyLE b f w →
      ∃ q N g, groundCrossChoice w b f q N g ∧ groundCrossSpec φ v f q N g) :
    ∃ C, embeds C w ∧ (∀ g, belongs g C → functionGraph g w w) ∧
      ∀ x, functionGraph x w w → ∃ f q N g, belongs g C ∧
        groundCrossChoice w b f q N g ∧ groundCrossSpec φ v f q N g ∧ groundWindow w x f q N := by
  obtain ⟨S,hs,_⟩ := ground_sequences w hw
  let u : Fin (n+2) → M := Fin.snoc (Fin.snoc v w) b
  obtain ⟨D,hd⟩ := ground_separate S (groundCrossTrialF φ).ex u
  have he (t : M) : belongs t D ↔ belongs t S ∧
      ∃ g, groundCrossSpec (groundCrossTrialF φ) v w b t g := by
    rw [hd t,BoundedFormula.realize_ex]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize D (groundCrossTrialF φ) u
    (fun t ht => ((he t).mp ht).2)
  obtain ⟨C,hC,_⟩ := hF.range
  have hr (t g : M) (h : graphAt F t g) :=
    (realize_groundCrossTrial φ v w b t g).mp (hf t g h)
  refine ⟨C,(hF.onto hC).reverse.trans
    (embeds.of_subset (fun t ht => ((he t).mp ht).1) (hs.countable hw (embeds.refl w))),?_,?_⟩
  · intro g hg
    obtain ⟨t,ht⟩ := (hC g).mp hg
    obtain ⟨_,_,_,_,hc,_⟩ := hr t g ht
    exact hc.2.2.2.2
  intro x hx
  obtain ⟨f,hf,hfb,hfx⟩ := ground_pair_envelope hw hb hx
  obtain ⟨q,N,g,hc,hφ⟩ := h f hf (hfb.eventually hw)
  obtain ⟨j,hj,hNj,_⟩ := hc.2.2.1.1.2 N hc.2.2.2.1
  obtain ⟨m,hm,hs'⟩ := hw.1.2 j hj
  have hmw := hw.transitive m hm
  obtain ⟨t,ht,htx⟩ := ground_graph_restrict x m w (fun k hk => by
    obtain ⟨a,ha,hka,_⟩ := hx.2 k (hmw k hk)
    exact ⟨a,ha,hka⟩) (fun k hk _ _ => hx.single (hmw k hk))
  have hwin : groundWindow m t f q N :=
    ⟨N,j,fun _ => id,hNj,(hs' j).mpr (.inr rfl),
      fun k a c _ _ hka hkc => hfx k a c (hka.mono htx) hkc⟩
  have htd := (he t).mpr ⟨(hs t).mpr ⟨m,hm,ht⟩,g,
    (realize_groundCrossTrial φ v w b t g).mpr ⟨f,q,N,m,hc,hφ,hm,ht,hwin⟩⟩
  obtain ⟨G,hG,_⟩ := hF.entry htd
  obtain ⟨u,r,K,l,hu,hψ,hl,ht',hpass⟩ := hr t G hG
  exact ⟨u,r,K,G,(hC G).mpr ⟨t,hG⟩,hu,hψ,hpass.extend hw hl ht' hx htx⟩

theorem ground_cross (hw : omegaSet w) (hb : functionGraph b w w)
    (φ : Code (n+4)) (v : Fin n → M)
    (h : ∀ f, groundMonPlus w f → groundEventuallyLE b f w →
      ∃ q N g, groundCrossChoice w b f q N g ∧ groundCrossSpec φ v f q N g) :
    ∃ f q N g f' q' N' g',
      groundCrossChoice w b f q N g ∧ groundCrossSpec φ v f q N g ∧
      groundCrossChoice w b f' q' N' g' ∧ groundCrossSpec φ v f' q' N' g' ∧
      groundWindow w g' f q N ∧ groundWindow w g f' q' N' := by
  obtain ⟨C,hC,hG,hcover⟩ := ground_countable_windows hw hb φ v h
  obtain ⟨d,hd,hcd⟩ := ground_countable_baire_bound hw hC hG
  obtain ⟨f',hf',hfb,hfd⟩ := ground_pair_envelope hw hb hd
  obtain ⟨q',N',g',hc',hφ'⟩ := h f' hf' (hfb.eventually hw)
  obtain ⟨f,q,N,g,hg,hc,hφ,hw'⟩ := hcover g' hc'.2.2.2.2
  have hgf := groundEventuallyLE.trans hw hd (hcd g hg) (hfd.eventually hw)
  exact ⟨f,q,N,g,f',q',N',g',hc,hφ,hc',hφ',hw',
    hgf.window hw (hG g hg) hc'.2.2.1.1 hc'.2.2.2.1⟩

end Michael.Internal
