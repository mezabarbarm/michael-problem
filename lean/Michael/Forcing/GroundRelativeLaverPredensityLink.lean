module

public import Michael.Forcing.GroundRelativeLaverPredensityCompose
public import Michael.Forcing.GroundRelativeLaverLimitAdvance

/-!
# A limit link using thinning outside the hull

B need not belong to U; only its members and their restrictions do.
The result builds a thread and a link, not a strong thread. Continued
support at the new cut must be checked separately.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {T C κ K γ i j σ τ D Y V : M}

theorem groundLocalAdvance.limit_link
    (h : groundLocalAdvance P R Q Z τ U)
    (hr : preorderOn P R) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hP : groundLayer T C w i P R)
    (hQ : groundLayer T C w j Q Z) (hij : isSubset i j)
    (hπ : groundHistoryProjection π S P i) (hσ : groundHistoryProjection σ S Q j)
    (hτ : groundHistoryProjection τ Q P i)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π W V) (hn : groundNextRequest R L π V D Y)
    (hd : isSubset D S) (hby : isSubset B Y) (hbu : isSubset B U)
    (hu : ∀ x y, belongs x U → graphAt σ x y → belongs y U)
    (hpre : groundProjectedPredense R π B p) :
    ∃ q F, belongs q Q ∧ groundRestriction p q i ∧ groundMasterOn Q Z U q ∧
      groundProjectedPredense Z σ B q ∧ groundThread Q Z σ B F ∧
      (∀ a x, graphAt F a x → belongs x U ∧ belongs x D ∧ belongs x B) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j F →
        groundLaverLimitLink T S L A i j q := by
  have hbs : isSubset B S := fun x hx => hd x ((hn x).mp (hby x hx)).1
  obtain ⟨E,he,_⟩ := ground_graph_image hσ.1 hbs
  have heu : isSubset E U := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (he y).mp hy
    exact hu x y (hbu _ hx) hxy
  have hepre : groundProjectedPredense R τ E p := by
    intro a ha
    obtain ⟨x,hx,c,hxc,hac⟩ := hpre a ha
    obtain ⟨y,hyq,hxy,_⟩ := hσ.1.2 x (hbs _ hx)
    obtain ⟨d,_,hyd,_⟩ := hτ.1.2 y hyq
    obtain rfl := hπ.1.single (hbs _ hx) hxc (hπ.compose_at hS.1 hσ hτ hxy hyd)
    exact ⟨y,(he y).mpr ⟨x,hx,hxy⟩,_,hyd,hac⟩
  obtain ⟨q,hqp,hq,hhit⟩ := h.hit hr hp hm (he.subset hσ.1 hbs) heu hepre
  obtain ⟨F,hF⟩ := ground_thread hz hσ.1 hbs
  refine ⟨q,F,(show functionOn τ Q from ⟨P,hτ.1⟩).domain hqp,hτ.2 _ _ hqp,hq,?_,hF,?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,hay⟩ := hhit a ha
    obtain ⟨x,hx,hxy⟩ := (he y).mp hy
    exact ⟨x,hx,y,hxy,hay⟩
  · intro a x hax
    have hx := (hF.entry hax).2
    exact ⟨hbu _ hx,((hn x).mp (hby _ hx)).1,hx⟩
  · intro I A hA hv hf
    exact hn.limit_link hS hπ hσ hQ hP hr hij hA hv hf ht hF hby

end Michael.Internal
