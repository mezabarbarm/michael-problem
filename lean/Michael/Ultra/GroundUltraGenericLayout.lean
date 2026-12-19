module

public import Michael.Ultra.GroundUltraGenericEvaluation

/-! # The layout and domination requests in the actual ultrafilter extension -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {z E H V W : hg.Extension ho.preorder} {C F : M}

theorem ultraBranch.layout (hz : hg.ultraBranch ho w Ω L U z)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hc : groundUltraChain (hg.embed ho w) z E H)
    (htab : groundNodeTables w t C F)
    (hV : hg.ultraEvaluation ho w C z V) (hW : hg.ultraEvaluation ho w F z W) :
    ∃ B, groundSlowLayout (hg.embed ho w) B E W H V := by
  let _ := hg.zfc ho
  apply hc.layout (hg.embed_omega ho hw) hW.fn hV.fn
  · intro x y hxy
    obtain ⟨i,s,l,_,hsi,hs,hsl,rfl,rfl⟩ := hW.trace x y hxy
    rcases htab.cut s l hsl i hsi with ⟨h0,hl⟩|⟨j,e,A,hji,hje,hp⟩
    · exact .inl ⟨hg.embed_empty ho h0,hg.embed_empty ho hl⟩
    · exact .inr ⟨_,_,_,hg.embed_successor ho hji,
        ((hg.embed_graph ho s j e).mpr hje).mono hs.2,(hg.embed_pair ho e l A).mpr hp⟩
  · intro j x y A v k b hjx hxy hjA hv hkb
    obtain ⟨i,s,r,hi,hsi,hs,hsr,rfl,rfl⟩ := hV.trace x y hxy
    obtain ⟨j,hji,rfl⟩ := (hg.belongs_embed_iff ho j i).mp hjx
    obtain ⟨e,hje,_⟩ := hsi.entry hji
    have hze := ((hg.embed_graph ho s j e).mpr hje).mono hs.2
    have he := hz.fn.value (hc.entries.domain hze) hze
    obtain ⟨m,D,hp,_⟩ := (h.1 e).mp ((hg.embed_mem ho e Ω).mp he)
    obtain ⟨a,_,ha,_⟩ := hc.lengths.2 _ (hc.rows.domain hjA)
    obtain rfl := ((hc.pairing _ _ _ _ hze hjA ha).1.inj ((hg.embed_pair ho e m D).mpr hp)).2
    obtain ⟨v,hv0,rfl⟩ := (hg.belongs_embed_iff ho v D).mp hv
    obtain ⟨k,b,hkb0,rfl,rfl⟩ := (hg.graph_embed_iff ho v k b).mp hkb
    have hb := htab.ceiling s r hsr j e hje m D hp v hv0 k b hkb0
    have hr := htab.prev.value ((show functionOn C t from ⟨_,htab.prev⟩).domain hsr) hsr
    exact (hg.embed_subset ho b r).mpr ((hw.member_ordinal hr).1 b hb)

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem ultra_layout (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t) :
    ∃ z B E F H C, hg.ultraBranch ho w Ω L U z ∧ groundUltraChain (hg.embed ho w) z E H ∧
      groundSlowLayout (hg.embed ho w) B E F H C ∧ functionGraph C (hg.embed ho w) (hg.embed ho w) ∧
      groundSlowRequests (hg.embed ho w) E (hg.ultraOld ho w) := by
  obtain ⟨z,hz⟩ := hg.ultra_branch ho hw h
  obtain ⟨E,H,hc⟩ := hz.chain h
  obtain ⟨C,F,htab⟩ := h.2.2.2.2.2.2.2.tables hw h.1
  obtain ⟨V,hV⟩ := hz.evaluate hw h htab.prev
  obtain ⟨W,hW⟩ := hz.evaluate hw h htab.left
  obtain ⟨B,hB⟩ := hz.layout hw h hc htab hV hW
  exact ⟨z,B,E,W,H,V,hz,hc,hB,hV.fn,hz.requests hw h hc⟩

end GroundGeneric
end Michael.Internal
