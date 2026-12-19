module

public import Michael.Forcing.GroundTailFactorTransfer
public import Michael.Forcing.GroundFactorCapture

/-!
# Composition between two actual quotients

The last factor is read in M[Gj].  Its Laver property transfers to
M[Gi][Gj/Gi] by comparison on traces of subsets of old sets. This
avoids an external induction on the names of a possibly ill-founded
model and works also for new decision tables with arbitrary labels.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T U τ σ w : M} {A B ρ : hg.Extension ho.preorder}

section
variable [hg.Extension ho.preorder ⊨ ZFC.theory]
variable {J : Set (hg.Extension ho.preorder)} {t : hg.Extension ho.preorder}
variable {hJ : GroundGeneric Q Z J} {ht : forcingOrder Q Z t}
variable {D E : hJ.Extension ht.preorder}

theorem GroundTailFactor.presentation (r : GroundTailFactor hg ho τ A B Q Z ρ)
    (f : GroundFactor hg ho π S L Q Z) (k : GroundFactor hg ho σ T U A B) (h : GroundProjection τ T U S L)
    (he : ∀ x y p, graphAt τ x y → graphAt π y p → graphAt σ x p)
    (hH : GroundGeneric S L H) (hG : {p | ∃ s ∈ H, graphAt π s p} = G)
    (hj : hg.embed ho '' H = J) (g : GroundFactor hJ ht ρ A B D E) :
    GroundTailPresentation (hJ.embed ht ∘ hg.embed ho) T U
      (fun x => ∃ s ∈ H, graphAt τ x s) D E := by
  have sub : ∀ x, (∃ s ∈ H, graphAt τ x s) → belongs x T := by
    rintro x ⟨s,_,hxs⟩
    exact (show functionOn τ T from ⟨S,h.graph⟩).domain hxs
  have inside (x s) (hs : s ∈ H) (hxs : graphAt τ x s) :
      belongs (hg.embed ho x) A := by
    obtain ⟨p,_,hsp,_⟩ := f.projection.graph.2 s (hH.domain hs)
    have hp : p ∈ G := hG ▸ (show p ∈ {p | ∃ s ∈ H, graphAt π s p} from ⟨s,hs,hsp⟩)
    exact k.active.mpr ⟨p,hp,he x s p hxs hsp⟩
  have carrier (u) : belongs u D ↔ ∃ x, (∃ s ∈ H, graphAt τ x s) ∧
      u = hJ.embed ht (hg.embed ho x) := by
    rw [g.carrier]
    constructor
    · rintro ⟨v,y,hvy,hy,rfl⟩
      obtain ⟨hv,hd⟩ := (r.read _ _).mp hvy
      obtain ⟨x,_,_,_,rfl⟩ := (k.carrier _).mp hv
      rw [← hj] at hy
      obtain ⟨s,hs,rfl⟩ := hy
      exact ⟨x,⟨s,hs,(hg.embed_graph ho _ _ _).mp hd⟩,rfl⟩
    · rintro ⟨x,⟨s,hs,hxs⟩,rfl⟩
      refine ⟨_,hg.embed ho s,(r.read _ _).mpr
        ⟨inside x s hs hxs,(hg.embed_graph ho _ _ _).mpr hxs⟩,?_,rfl⟩
      rw [← hj]
      exact ⟨s,hs,rfl⟩
  have mem (x) : belongs (hJ.embed ht (hg.embed ho x)) D ↔ ∃ s ∈ H, graphAt τ x s := by
    refine (carrier _).trans ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,he'⟩
    exact (hg.embed_injective ho (hJ.embed_injective ht he')).symm ▸ hy
  refine ⟨sub,carrier,g.preorder,?_⟩
  intro x y
  simp only [Function.comp_apply,g.rel,mem,hJ.embed_graph]
  refine and_congr_right fun hx => and_congr_right fun _ => ⟨k.down,?_⟩
  obtain ⟨s,hs,hxs⟩ := hx
  exact k.up (inside x s hs hxs)

theorem GroundTailFactor.last_laver (r : GroundTailFactor hg ho τ A B Q Z ρ)
    (f : GroundFactor hg ho π S L Q Z) (k : GroundFactor hg ho σ T U A B)
    (h : GroundProjection τ T U S L)
    (he : ∀ x y p, graphAt τ x y → graphAt π y p → graphAt σ x p)
    (hc : forcingOrder S L c) (hw : omegaSet w) (hH : GroundGeneric S L H)
    (hG : {p | ∃ s ∈ H, graphAt π s p} = G)
    (hj : hg.embed ho '' H = J) (g : GroundFactor hJ ht ρ A B D E)
    (hl : hH.hasFactorLaver hc τ T U w) :
    groundLaver D E (hJ.embed ht (hg.embed ho w)) := by
  let _ := hH.zfc hc
  let _ := hJ.zfc ht
  obtain ⟨X,Y,hX,hY⟩ := hl
  have h1 := hg.tail_check ho hw
  have h2 := hJ.tail_check ht h1.omega
  exact (f.trace hH hc hG hJ hj ht).transfer (h1.comp h2) (hH.tail_check hc hw)
    (r.presentation f k h he hH hG hj g) hX.presentation hY

end

theorem GroundFactor.compose_laver [Countable M] (f : GroundFactor hg ho π S L Q Z)
    (k : GroundFactor hg ho σ T U A B) (h : GroundProjection τ T U S L)
    (he : ∀ x y p, graphAt τ x y → graphAt π y p → graphAt σ x p)
    (hc : forcingOrder S L c) (honto : ∀ p, belongs p P → ∃ x, graphAt π x p)
    (hw : omegaSet w) (hf : groundLaver Q Z (hg.embed ho w))
    (hl : ∀ H (hH : GroundGeneric S L H), {p | ∃ s ∈ H, graphAt π s p} = G →
      hH.hasFactorLaver hc τ T U w) : groundLaver A B (hg.embed ho w) := by
  let _ := hg.zfc ho
  let _ : Countable (hg.Extension ho.preorder) := (hg.interpret_surjective ho.preorder).countable
  obtain ⟨ρ,r⟩ := f.tail k h he
  have ht := f.forcing hc honto
  apply r.projection.compose_factor_laver k.preorder ht (hg.embed_omega ho hw) hf
  intro s hs
  obtain ⟨J,hsJ,hJ⟩ := exists_groundGeneric f.preorder hs
  obtain ⟨H,hH,hG,hj⟩ := f.recover hJ
  obtain ⟨D,E,g⟩ := r.projection.factor k.preorder hJ ht
  exact ⟨J,hJ,hsJ,D,E,g,r.last_laver f k h he hc hw hH hG hj g (hl H hH hG)⟩

end Michael.Internal
