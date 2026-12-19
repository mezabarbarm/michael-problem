module

public import Michael.Ultra.GroundSimultaneous

/-!
# Adjoining one of two rules to a uniform family

The empty marker records a fixed cell and a nonempty marker uses the
new bound for a selector. If both possible extensions fail, the first
failure has a countable list of finite windows. This gives crossing
certificates against a second failure and a common row for both.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w A b f R N l q G x r S k B : M}

def groundRuleFor (S k f r : M) : Prop :=
  (isEmptySet k ∧ pairCode r S k) ∨ (¬isEmptySet k ∧ pairCode r S f)

def groundRuleForF (S k f r : Fin n) : Code n :=
  (isEmptySetF k ⊓ pairCodeF r S k) ⊔ (notQ (isEmptySetF k) ⊓ pairCodeF r S f)

theorem realize_groundRuleFor (S k f r : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRuleForF S k f r).Realize a v ↔ groundRuleFor (v S) (v k) (v f) (v r) := by
  simp only [groundRuleForF,groundRuleFor,notQ,BoundedFormula.realize_not,
    BoundedFormula.realize_sup,BoundedFormula.realize_inf,realize_isEmptySet,realize_pairCode]

def groundUltraAdmits (Ω w A r f : M) : Prop :=
  ∀ R N l q G, groundUltraDemand w A R N l q G →
    ∃ e, groundUltraSolved Ω w f R N l q G e ∧ groundUltraAccept w r q N e

def groundUltraFailure (Ω w A S k f q N x : M) : Prop :=
  ∃ r R l G, groundRuleFor S k f r ∧ groundUltraDemand w A R N l q G ∧
    (∀ g, belongs g G → groundUltraAbove x g) ∧
    ∀ e, groundUltraSolved Ω w f R N l q G e → ¬groundUltraAccept w r q N e

def groundUltraFailureF : Code 9 :=
  exQ (exQ (exQ (exQ (groundRuleForF 3 4 5 9 ⊓ (groundUltraDemandF 1 2 10 7 11 6 12 ⊓
    (allQ (impQ (belongsF 13 12) (groundUltraAboveF 8 13)) ⊓
      allQ (impQ (groundUltraSolvedF 0 1 5 10 7 11 6 12 13)
        (notQ (groundUltraAcceptF 1 9 6 7 13)))))))))

theorem realize_groundUltraFailure (Ω w A S k f q N x : M) :
    groundCrossSpec groundUltraFailureF ![Ω,w,A,S,k] f q N x ↔
      groundUltraFailure Ω w A S k f q N x := by
  simp only [groundCrossSpec,groundUltraFailureF,groundUltraFailure,exQ,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_groundRuleFor,
    realize_groundUltraDemand,realize_belongs,realize_groundUltraAbove,
    realize_groundUltraSolved,realize_groundUltraAccept]
  rfl

def groundRulePossible (Ω w A b S k : M) : Prop :=
  ∃ f r, groundMonPlus w f ∧ groundEventuallyLE b f w ∧ groundRuleFor S k f r ∧
    groundUltraAdmits Ω w A r f

variable [M ⊨ ZFC.theory]

theorem groundUltraAdmits.adjoin (h : groundUltraAdmits Ω w A r f)
    (hB : ∀ y, belongs y B ↔ belongs y A ∨ y = r) : groundUltraUniform Ω w B f := by
  intro R N l q G hd
  obtain ⟨T,ht,_⟩ := ground_regular_inf R A
  obtain ⟨e,⟨he,m,D,hp,hN,hl,hr,hg,hex⟩,ha⟩ :=
    h T N l q G ⟨hd.1.of_subset (fun x hx => ((ht x).mp hx).1),
      (fun x hx => ((ht x).mp hx).2),hd.2.2⟩
  refine ⟨e,he,m,D,hp,hN,hl,?_,hg,hex⟩
  intro y hy
  rcases (hB y).mp (hd.2.1 y hy) with hy'|rfl
  · exact hr y ((ht y).mpr ⟨hy,hy'⟩)
  · exact ha

theorem groundRulePossible.failure (h : ¬groundRulePossible Ω w A b S k)
    (hw : omegaSet w) (hf : groundMonPlus w f) (hbf : groundEventuallyLE b f w) :
    ∃ q N x, groundCrossChoice w b f q N x ∧
      groundCrossSpec groundUltraFailureF ![Ω,w,A,S,k] f q N x := by
  obtain ⟨r,hr⟩ : ∃ r, groundRuleFor S k f r := by
    by_cases hk : isEmptySet k
    · obtain ⟨r,hr⟩ := pairCode_exists S k
      exact ⟨r,.inl ⟨hk,hr⟩⟩
    obtain ⟨r,hr⟩ := pairCode_exists S f
    exact ⟨r,.inr ⟨hk,hr⟩⟩
  have hn : ¬groundUltraAdmits Ω w A r f := fun h' => h ⟨f,r,hf,hbf,hr,h'⟩
  unfold groundUltraAdmits at hn
  push Not at hn
  obtain ⟨R,N,l,q,G,hd,he⟩ := hn
  have hg := hd.2.2.2.2.2
  obtain ⟨x,hx,hg'⟩ := ground_finite_baire_bound hw hg.1 (fun g h => (hg.2.2 g h).1)
  exact ⟨q,N,x,⟨hf,hbf,hd.2.2.2.2.1,hd.2.2.1,hx⟩,
    (realize_groundUltraFailure _ _ _ _ _ _ _ _ _).mpr ⟨r,R,l,G,hr,hd,hg',he⟩⟩

theorem groundUltraUniform.adjoin {S' k' : M} (h : groundUltraUniform Ω w A b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (pick : ∀ f r f' r', groundMonPlus w f → groundMonPlus w f' →
      groundRuleFor S k f r → groundRuleFor S' k' f' r' →
      ∀ e q N q' N', belongs e Ω →
        (∀ m D, pairCode e m D → ∀ t, belongs t D →
          ¬groundWindow m t f q N → groundWindow m t f' q' N') →
        groundUltraAccept w r q N e ∨ groundUltraAccept w r' q' N' e) :
    groundRulePossible Ω w A b S k ∨ groundRulePossible Ω w A b S' k' := by
  by_contra! hn
  obtain ⟨C,hC,hG,hcover⟩ := ground_countable_windows hw hb
    groundUltraFailureF ![Ω,w,A,S,k] (fun _ hf hbf => groundRulePossible.failure hn.1 hw hf hbf)
  obtain ⟨d,hd,hcd⟩ := ground_countable_baire_bound hw hC hG
  obtain ⟨f',hf',hfb,hfd⟩ := ground_pair_envelope hw hb hd
  obtain ⟨q',N',x',hc',hφ'⟩ := groundRulePossible.failure hn.2 hw hf' (hfb.eventually hw)
  obtain ⟨f,q,N,x,hx,hc,hφ,hw'⟩ := hcover x' hc'.2.2.2.2
  have hxf := groundEventuallyLE.trans hw hd (hcd x hx) (hfd.eventually hw)
  obtain ⟨r,R,l,G,hr,hR,hX,hfail⟩ := (realize_groundUltraFailure _ _ _ _ _ _ _ _ _).mp hφ
  obtain ⟨r',R',l',G',hr',hR',hX',hfail'⟩ :=
    (realize_groundUltraFailure _ _ _ _ _ _ _ _ _).mp hφ'
  obtain ⟨e,he,he',hsep⟩ := h.simultaneous hw hΩ hb hR hR' hc hc' hX hX' hw'
    (hxf.window hw (hG x hx) hc'.2.2.1.1 hc'.2.2.2.1)
  exact (pick f r f' r' hc.1 hc'.1 hr hr' e q N q' N' he.1 hsep).elim
    (hfail e he) (hfail' e he')

end Michael.Internal
