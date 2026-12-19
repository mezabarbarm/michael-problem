module

public import Michael.Ultra.GroundTransfer
public import Michael.First.GroundLabelCoordinates

/-!
# An open lower cover for a fixed finite specification

An entry covers x when it solves every demand with the given finite
data whose delay and requests are at most x on the length of that row.
Thus a single row witnesses a whole lower neighborhood. The formula
also enforces initial color agreement on the entry.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w C R N l P b c v p O q G h g k : M}

def groundSpecOpen (Ω w C R N l P b c v p e x : M) : Prop :=
  (∀ z, graphAt c e z → samePrefix v z p) ∧ ∃ m D, pairCode e m D ∧
    ∀ q G, groundUltraDemand w C R N l q G → groundRequestWords l G P →
      groundAboveOn m x q → (∀ g, belongs g G → groundAboveOn m x g) →
      groundUltraSolved Ω w b R N l q G e

def groundSpecOpenF : Code 13 :=
  allQ (impQ (graphAtF 8 11 13) (samePrefixF 9 13 10)) ⊓
    exQ (exQ (pairCodeF 11 13 14 ⊓ allQ (allQ
      (impQ (groundUltraDemandF 1 2 3 4 5 15 16) (impQ (groundRequestWordsF 5 16 6)
        (impQ (groundAboveOnF 13 12 15)
          (impQ (allQ (impQ (belongsF 17 16) (groundAboveOnF 13 12 17)))
            (groundUltraSolvedF 0 1 7 3 4 5 15 16 11))))))))

variable [M ⊨ ZFC.theory]

theorem ground_spec_open (Ω w C R N l P b c v p : M) :
    ∃ O, ∀ e x, graphAt O e x ↔ belongs e Ω ∧ functionGraph x w w ∧
      groundSpecOpen Ω w C R N l P b c v p e x := by
  obtain ⟨B,hB,_⟩ := ground_functions w w
  obtain ⟨O,hO⟩ := ground_definable_relation Ω B groundSpecOpenF ![Ω,w,C,R,N,l,P,b,c,v,p]
    (groundSpecOpen Ω w C R N l P b c v p) (by
      intro e x
      simp only [groundSpecOpenF,groundSpecOpen,allQ,exQ,impQ,BoundedFormula.realize_all,
        BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
        realize_graphAt,realize_samePrefix,realize_pairCode,realize_groundUltraDemand,
        realize_groundRequestWords,realize_groundAboveOn,realize_belongs,
        realize_groundUltraSolved]
      rfl)
  exact ⟨O,fun e x => (hO e x).trans (and_congr_right fun _ =>
    and_congr_left fun _ => hB x)⟩

theorem groundUltraUniform.spec_cover (hu : groundUltraUniform Ω w C b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hc : functionOn c Ω)
    (hvec : ∀ e x, graphAt c e x → functionGraph x w w)
    (hv : functionGraph v w w) (hcell : groundColorCells w c v C)
    (hd : groundUltraDemand w C R N l q G) (hp : groundRequestWords l G P)
    (hpw : belongs p w) (hO : ∀ e x, graphAt O e x ↔ belongs e Ω ∧ functionGraph x w w ∧
      groundSpecOpen Ω w C R N l P b c v p e x) :
    ∀ x, functionGraph x w w → ∃ m, belongs m w ∧ ∃ s,
      groundRestriction s x m ∧ ∃ e, belongs e Ω ∧
      ∀ z, functionGraph z w w → groundUltraAbove s z → graphAt O e z := by
  intro x hx
  obtain ⟨hR,hRC,hn,hl,_,hG,hne,hreq⟩ := hd
  obtain ⟨y,H,hy,hyx,hH,hne',hu',honto⟩ := ground_stretch hw hl hG hne hreq hx
  obtain ⟨e,hsol,he'⟩ := hu.solve_prefix hw hc hvec hv hcell
    ⟨hR,hRC,hn,hl,hy,hH,hne',fun u hu => (hu' u hu).1⟩ hpw
  obtain ⟨m,D,hm,_⟩ := hsol.2
  have hmw := (hΩ.row hsol.1 hm).1
  obtain ⟨s,hs,hs'⟩ := hx.prefix (hw.transitive m hmw)
  refine ⟨m,hmw,s,hs',e,hsol.1,fun z hz hsz =>
    (hO e z).mpr ⟨hsol.1,hz,he',m,D,hm,?_⟩⟩
  intro q' G' hd' hp' hzq hzg
  have req := hd'.2.2.2.2.2.2.2
  have hyz : groundAboveOn m y z := by
    intro i a b hi ha hb
    obtain ⟨d,_,hd,_⟩ := hs.2 i hi
    exact fun r hr => hyx i d b (hd.mono hs'.2) hb r (hsz i a d ha hd r hr)
  refine hsol.transfer hw hΩ hm hy hd'.2.2.2.2.1.1
    (hyz.trans hzq (hw.transitive m hmw) hz) (fun g h => (req g h).1)
    (fun g h => hyz.trans (hzg g h) (hw.transitive m hmw) hz)
    (fun u h => ⟨(hu' u h).1.1,(hu' u h).2.1⟩) ?_ ?_
  · intro g' hg'
    obtain ⟨g,hg,heq⟩ := hp'.match_prefix hp hw hl hreq hg' (req _ hg').1
    obtain ⟨u,hU,hs⟩ := honto g hg
    exact ⟨u,hU,hs.trans heq.symm⟩
  · intro u hU
    obtain ⟨g,hg,hs⟩ := (hu' u hU).2.2
    obtain ⟨g',hg',heq⟩ := hp.match_prefix hp' hw hl req hg (hreq _ hg).1
    exact ⟨g',hg',hs.trans heq⟩

def groundSpecSolved (Ω w C R N l P b D : M) : Prop :=
  ∀ q G, groundUltraDemand w C R N l q G → groundRequestWords l G P →
    ∃ e, belongs e D ∧ groundUltraSolved Ω w b R N l q G e

theorem groundUltraUniform.thin_spec (hu : groundUltraUniform Ω w C b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hh : functionGraph h w w)
    (hc : functionOn c Ω) (hvec : ∀ e x, graphAt c e x → groundColorVector w h x)
    (hv : functionGraph v w w) (hcell : groundColorCells w c v C)
    (hg : groundWidth w g) (hk : belongs k w) (hne : ¬isEmptySet k)
    (hd : groundUltraDemand w C R N l q G) (hp : groundRequestWords l G P) :
    ∃ D, isSubset D Ω ∧ groundColorBatch c D g v k ∧ groundSpecSolved Ω w C R N l P b D := by
  obtain ⟨p,hp',hcut⟩ := hg.small_prefix hw hk
  obtain ⟨O,hO⟩ := ground_spec_open Ω w C R N l P b c v p
  obtain ⟨u,hu',hall⟩ := ground_open_lower_cover hw hh hc hvec
    (hu.spec_cover hw hΩ hc (fun e x h => (hvec e x h).1) hv hcell hd hp hp' hO)
  obtain ⟨A,ha,hcov,hthin⟩ := hall g hg
  obtain ⟨D,hD⟩ := ground_separate A (allQ (impQ (graphAtF 0 3 4) (samePrefixF 1 4 2))) ![c,v,p]
  have hde (e : M) : belongs e D ↔ belongs e A ∧ ∀ z, graphAt c e z → samePrefix v z p := by
    simp only [hD,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_graphAt,realize_samePrefix]
    rfl
  refine ⟨D,fun e he => ha e ((hde e).mp he).1,?_,?_⟩
  · intro i a d hia hid
    have hi := (show functionOn g w from ⟨w,hg.1⟩).domain hia
    obtain ⟨r,_,hir,_⟩ := hu'.1.2 i hi
    obtain ⟨X,hX,_,hocc⟩ := hthin i a r hia hir
    refine ⟨X,hX,fun h => (hne h).elim,?_⟩
    rintro y ⟨e,he,z,hz,hiy⟩
    obtain ⟨hea,he'⟩ := (hde e).mp he
    exact ⟨hocc y ⟨e,hea,z,hz,hiy⟩,fun hka =>
      hv.single hi ((he' z hz i (hcut i a hia hka) y).mpr hiy) hid⟩
  · intro q' G' hd' hp''
    obtain ⟨hq',hG',_,hreq⟩ := hd'.2.2.2.2
    obtain ⟨x,hx,hx'⟩ := ground_finite_baire_bound hw hG' (fun g h => (hreq _ h).1)
    obtain ⟨y,hy,hyx,hyq⟩ := ground_pair_envelope hw hx hq'.1
    obtain ⟨e,he,heo⟩ := hcov y hy.1
    obtain ⟨_,_,he',m,_,_,hsol⟩ := (hO e y).mp heo
    refine ⟨e,(hde e).mpr ⟨he,he'⟩,hsol q' G' hd' hp'' (fun i a b _ => hyq i a b) ?_⟩
    intro g hg i a d _ ha hd
    obtain ⟨r,_,hr,_⟩ := hx.2 i ((show functionOn g w from ⟨w,(hreq _ hg).1⟩).domain ha)
    exact fun z hz => hyx i r d hr hd z (hx' g hg i a r ha hr z hz)

end Michael.Internal
