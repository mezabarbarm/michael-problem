module

public import Michael.First.GroundLabelCone

/-!
# Richness and predensity of the fusion limit

Each cylinder meeting the cone meets a terminal family, giving a child
that preserves any prescribed test in that cylinder. Away from the
terminal closure, only finitely many children need be considered.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelAvoid (w X F f P b k : M) : Prop :=
  ∃ s, groundFiniteSequence s w w ∧ isSubset b s ∧ groundLabelHits P s ∧ ∀ j, belongs j k → ∀ y,
    graphAt f j y → ∀ Q, groundLabelCone w X F y Q → ¬ groundLabelHits Q s

def groundLabelAvoidF (w X F f P b k : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  exQ (groundFiniteSequenceF (Fin.last n) w.castSucc w.castSucc ⊓ (isSubsetF b.castSucc (Fin.last
    n) ⊓ (groundLabelHitsF P.castSucc (Fin.last n) ⊓ allQ (impQ (belongsF (Fin.last (n+1))
    k.castSucc.castSucc) (allQ (impQ (graphAtF (l3 f) (Fin.last (n+1)).castSucc (Fin.last (n+2)))
    (allQ (impQ (groundLabelConeF (l4 w) (l4 X) (l4 F) (Fin.last (n+2)).castSucc (Fin.last (n+3)))
    (notQ (groundLabelHitsF (Fin.last (n+3)) (l3 (Fin.last n))))))))))))

theorem realize_groundLabelAvoid (w X F f P b k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelAvoidF w X F f P b k).Realize env vec ↔ groundLabelAvoid (vec w) (vec X) (vec F)
      (vec f) (vec P) (vec b) (vec k) := by
  simp only [groundLabelAvoidF, groundLabelAvoid, exQ, allQ, impQ, notQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_groundFiniteSequence,
    realize_isSubset, realize_groundLabelHits, realize_belongs, realize_graphAt,
    realize_groundLabelCone, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X D H E S J L F C P Q V G v j k s t x y f b i z U : M}

theorem groundLabelHits.prefix (hh : groundLabelHits P s) (hs : isSubset b s) :
    groundLabelHits P b := by
  obtain ⟨y,hy,hsy⟩ := hh
  exact ⟨y,hy,fun p hp => hsy p (hs p hp)⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelCone.unique (hq : groundLabelCone w X F x Q)
    (hv : groundLabelCone w X F x V) : Q = V := by
  obtain ⟨U,hu,hq⟩ := hq
  obtain ⟨T,ht,hv⟩ := hv
  obtain rfl := extensionality (fun y => (hu y).trans (ht y).symm)
  exact extensionality fun y => (hq y).trans (hv y).symm

theorem groundLabelRun.pieces_in (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (hu : groundLabelPieces F x U) : isSubset U X := by
  obtain ⟨P,v,i,ht,hp,_⟩ := (h.states _).mp hx
  exact fun z hz => ((h.carrier _).mp hp).1.1 _ (h.pieces_below hx ht hu z hz)

theorem groundLabelRun.request (h : groundLabelRun w A d X D H E S J L F)
    (hc : atomLookup F x C f) (hs : groundFiniteSequence s w w)
    (hh : groundLabelHits C s) (ht : groundLabelRequest w A t) :
    ∃ j y Q k, groundLabelEdge F x j y ∧ groundLabelTag y Q t k ∧
      ∀ z, belongs z Q → isSubset s z := by
  have hx := h.rows.domain hc.choose_spec.2
  obtain ⟨_,_,_,hx',_⟩ := (h.states x).mp hx
  obtain ⟨_,hf,_,k,_,_,hn⟩ := h.info hx' hc
  obtain ⟨j,hj⟩ := h.schedule.2.2 s t hs ht
  have hjw := h.schedule.1.domain hj.choose_spec.2
  obtain ⟨y,_,hy,_⟩ := hf.2 j hjw
  obtain ⟨s',t',Q,hj',hy',hq⟩ := hn _ _ hy
  obtain ⟨rfl,rfl⟩ := h.schedule.1.atom_single hj hj'
  exact ⟨j,y,Q,k,⟨C,f,hc,hy⟩,hy',hq.2.2.2.2.2 hh⟩

theorem groundLabelRun.condition (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (hq : groundLabelCone w X F x Q) :
    groundLabelCondition w A d X Q := by
  obtain ⟨P,v,i,ht,hp,_,hv,_⟩ := (h.states x).mp hx
  obtain ⟨C,f,hc⟩ := h.row hx
  obtain ⟨U,hu,hh⟩ := hq
  have hux := h.pieces_in hx hu
  obtain ⟨z,hz⟩ := (h.info ht hc).1.nonempty h.space ((h.carrier _).mp hp) hv
  refine ⟨hh.closed hux,⟨z,hh.contains hux z (hu.terminal (.refl _ _) hc z hz)⟩,?_⟩
  intro t htf hti s hs hhit B hb
  obtain ⟨a,ha,hsa⟩ := (hh.hits hux hs).mp hhit
  obtain ⟨u,T,g,hr,hg,ha⟩ := (hu _).mp ha
  obtain ⟨j,y,V,k,he,hy,hvs⟩ := h.request hg hs ⟨a,ha,hsa⟩ ⟨htf,hti⟩
  have hry := hr.trans he.reach
  obtain ⟨C',f',hc'⟩ := h.row (hry S hx h.forward)
  have ht' := (h.info hy hc').1
  apply ht'.2.1.mono
  intro r hr
  exact (hb _).mpr ⟨hh.contains hux r (hu.terminal hry hc' r hr),hvs r (ht'.1 r hr)⟩

theorem groundLabelRun.cone_split (h : groundLabelRun w A d X D H E S J L F)
    (hc : atomLookup F x C f) (hq : groundLabelCone w X F x Q)
    (hk : belongs k w) (hb : functionGraph b k w) (hs : groundFiniteSequence s w w) (hbs : isSubset b s)
    (hm : ¬ groundLabelHits C b) (hh : groundLabelHits Q s) :
    ∃ j y V, belongs j k ∧ graphAt f j y ∧ groundLabelCone w X F y V ∧ groundLabelHits V s := by
  have hx := h.rows.domain hc.choose_spec.2
  obtain ⟨U,hu,hq⟩ := hq
  obtain ⟨a,ha,hsa⟩ := (hq.hits (h.pieces_in hx hu) hs).mp hh
  obtain ⟨z,T,g,hr,hg,ha⟩ := (hu _).mp ha
  rcases h.split hx hr with rfl | ⟨j,y,⟨C',f',hc',hy⟩,hr'⟩
  · obtain ⟨rfl,rfl⟩ := h.rows.atom_single hc hg
    exact (hm ((show groundLabelHits C s from ⟨a,ha,hsa⟩).prefix hbs)).elim
  obtain ⟨rfl,rfl⟩ := h.rows.atom_single hc hc'
  obtain ⟨_,_,_,ht,_⟩ := (h.states _).mp hx
  obtain ⟨_,hf,_,_,_,_,hn⟩ := h.info ht hc
  obtain ⟨_,_,V,_,htag,href⟩ := hn _ _ hy
  have hjw := functionOn.domain (f := f) (A := w) ⟨S,hf⟩ hy
  have hys := hf.value hjw hy
  have hav := h.terminal hys htag hr' hg a ha
  have hjk : belongs j k := by
    by_contra hj
    have hkj : isSubset k j := by
      rcases ground_ordinal_compare (h.space.1.member_ordinal hk)
          (h.space.1.member_ordinal hjw) with he | he | he
      · exact (h.space.1.member_ordinal hjw).1 k he
      · exact he ▸ (show isSubset k k from fun _ ha => ha)
      · exact (hj he).elim
    exact hm (href.2.2.2.2.1.hits hb hkj
      ((show groundLabelHits V s from ⟨a,hav,hsa⟩).prefix hbs))
  obtain ⟨W,U',hw,hw'⟩ := h.cone hys
  exact ⟨j,y,W,hjk,hy,⟨_,hw,hw'⟩,a,
    hw'.contains (h.pieces_in hys hw) a (hw.terminal hr' hg a ha),hsa⟩

/-- Extend a cylinder meeting P so that it misses a closed family Q
which has no condition in common with P. -/
theorem groundLabelCondition.avoid (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hq : groundLabelClosed w X Q)
    (hn : ∀ V, groundLabelCondition w A d X V → isSubset V P → ¬ isSubset V Q)
    (hb : groundFiniteSequence b w w) (hh : groundLabelHits P b) :
    ∃ s, groundFiniteSequence s w w ∧ isSubset b s ∧ groundLabelHits P s ∧
      ¬ groundLabelHits Q s := by
  obtain ⟨V,hv,_⟩ := ground_label_slice P b
  have nsub := hn _ (hp.slice h hb hh hv) hv.subset
  unfold isSubset at nsub
  push Not at nsub
  obtain ⟨y,hy,hny⟩ := nsub
  obtain ⟨hyp,hby⟩ := (hv y).mp hy
  have hyx := hp.1.1 _ hyp
  have miss := mt (hq.2 y hyx) hny
  push Not at miss
  obtain ⟨s,hs,hsy,hns⟩ := miss
  rcases h.comparable hb hs hyx hby hsy with hbs | hsb
  · exact ⟨s,hs,hbs,⟨y,hyp,hsy⟩,hns⟩
  · exact ⟨b,hb,fun _ h => h,hh,fun he => hns (he.prefix hsb)⟩

/-- The internal induction allows arbitrarily long finite lists of children. -/
theorem groundLabelRun.avoid (h : groundLabelRun w A d X D H E S J L F)
    (hc : atomLookup F x C f) (hp : groundLabelCondition w A d X P)
    (hn : ∀ j y, graphAt f j y → ∀ V, groundLabelCone w X F y V →
      ∀ Q, groundLabelCondition w A d X Q → isSubset Q P → ¬ isSubset Q V)
    (hb : groundFiniteSequence b w w) (hh : groundLabelHits P b) (hk : belongs k w) :
    groundLabelAvoid w X F f P b k := by
  have ind := ground_omega_induction h.space.1 (groundLabelAvoidF 0 1 2 3 4 5 6)
    ![w,X,F,f,P,b]
  simp only [realize_groundLabelAvoid] at ind
  apply ind _ _ k hk
  · intro i hi
    exact ⟨b,hb,fun _ h => h,hh,fun j hj => (hi j hj).elim⟩
  · intro i hi ih l hil
    obtain ⟨s,hs,hbs,hps,hprev⟩ := ih
    obtain ⟨y,hy,hy',_⟩ := (h.children hc).2 i hi
    obtain ⟨V,hv⟩ := h.cone hy
    obtain ⟨t,ht,hst,hpt,hnt⟩ := hp.avoid h.space (h.condition hy hv).1
      (hn _ _ hy' _ hv) hs hps
    refine ⟨t,ht,fun z hz => hst z (hbs z hz),hpt,?_⟩
    intro j hj z hz Q hq hh
    rcases (hil j).mp hj with hj | rfl
    · exact hprev _ hj _ hz _ hq (hh.prefix hst)
    · obtain rfl := (h.children hc).single hi hy' hz
      obtain rfl := hv.unique hq
      exact hnt hh

/-- Every child cone is a condition. Their family is predense below the
parent cone, even though the terminal family introduces limit points. -/
theorem groundLabelRun.child (h : groundLabelRun w A d X D H E S J L F)
    (hx : belongs x S) (hq : groundLabelCone w X F x Q)
    (hp : groundLabelCondition w A d X P) (hpq : isSubset P Q) :
    ∃ j y V U, groundLabelEdge F x j y ∧ groundLabelCone w X F y V ∧
      groundLabelCondition w A d X U ∧ isSubset U P ∧ isSubset U V := by
  obtain ⟨_,_,_,ht,_⟩ := (h.states _).mp hx
  obtain ⟨C,f,hc⟩ := h.row hx
  have hsparse := (h.info ht hc).1.2.2 P hp
  push Not at hsparse
  obtain ⟨a,ha,hna⟩ := hsparse
  have hmiss : ¬ ∀ b, groundFiniteSequence b w w → isSubset b a → groundLabelHits C b :=
    fun he => hna ⟨hp.1.1 a ha,he⟩
  push Not at hmiss
  obtain ⟨b,⟨k,hk,hb⟩,hba,hcb⟩ := hmiss
  by_contra hn
  have havoid : ∀ j y, graphAt f j y → ∀ V, groundLabelCone w X F y V →
      ∀ U, groundLabelCondition w A d X U → isSubset U P → ¬ isSubset U V :=
    fun j y hy V hv U hu hup huv => hn ⟨j,y,V,U,⟨C,f,hc,hy⟩,hv,hu,hup,huv⟩
  obtain ⟨s,hs,hbs,⟨z,hz,hsz⟩,hprev⟩ := h.avoid hc hp havoid ⟨k,hk,hb⟩ ⟨a,ha,hba⟩ hk
  obtain ⟨j,y,V,hj,hy,hv,hv'⟩ := h.cone_split hc hq hk hb hs hbs hcb ⟨z,hpq z hz,hsz⟩
  exact hprev j hj y hy V hv hv'

end Michael.Internal
