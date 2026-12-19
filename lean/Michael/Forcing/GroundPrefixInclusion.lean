module

public import Michael.Forcing.GroundStageValues

/-! # Inclusion of the real sets of nested prefixes -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w κ C T β γ D V : M} {G : Set M}

theorem groundAtBits.mono (h : groundAtBits P β V) (hβγ : isSubset β γ) :
    groundAtBits P γ V := by
  intro i A hi p q a hp hq hpa hqa hpA
  obtain ⟨c,hc,_⟩ := hpa.1.restrict hβγ
  exact h i A hi p q c hp hq (hc.trans hpa) (hc.trans hqa) hpA

theorem GroundGeneric.prefix_real_mono (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hh : groundHistories P κ C w) (hd : groundProduct D w w)
    {Q S b F Q' S' b' F' : M}
    (hβ : groundPrefixStage P R T C w β Q S b F)
    (hγ : groundPrefixStage P R T C w γ Q' S' b' F') (hβγ : isSubset β γ)
    {f : hg.Extension ho.preorder}
    {z : (hg.project ho.preorder hβ.proj).Extension hβ.order.preorder}
    (hf : GroundRealTrace hg ho (hg.project ho.preorder hβ.proj) hβ.order w f z) :
    ∃ z' : (hg.project ho.preorder hγ.proj).Extension hγ.order.preorder,
      GroundRealTrace hg ho (hg.project ho.preorder hγ.proj) hγ.order w f z' := by
  let _ := hg.zfc ho
  let hb := hg.project ho.preorder hβ.proj
  let _ := hb.zfc hβ.order
  let hc := hg.project ho.preorder hγ.proj
  let _ := hc.zfc hγ.order
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  obtain ⟨Jb,hJb⟩ := hb.generic_value hβ.order
  obtain ⟨Jc,hJc⟩ := hc.generic_value hγ.order
  obtain ⟨W,hw,hr⟩ := hb.bits_of_subset hβ.order (hf.graph_trace hd).2.1
  obtain ⟨V,hv,hvw⟩ := hβ.proj.lift_bits ho.preorder hw
  obtain ⟨f',hf',_⟩ := ground_read_bits (hg.embed ho D) J (hg.embed ho V)
  have hfz := hvw.trace hβ.proj ho hβ.order hg hv hw hJ hJb hf' (hr Jb hJb)
  have he : f' = f := hfz.symm.unique (hf.graph_trace hd).symm
  have hat := (hvw.at_stage hβ hh hv hw).mono hβγ
  have hF' : functionOn F' P := ⟨Q',hγ.proj.graph⟩
  obtain ⟨W',hw',hvw'⟩ := hγ.project_bits_on ho.preorder hv
    (fun i A hA r s a hr hs => hat i A hA r s a (hF'.domain hr) (hF'.domain hs)
      (hγ.restrict.2 _ _ hr) (hγ.restrict.2 _ _ hs))
  obtain ⟨z',hz',_⟩ := ground_read_bits (hc.embed hγ.order D) Jc (hc.embed hγ.order W')
  have htrace := hvw'.trace hγ.proj ho hγ.order hg hv hw' hJ hJc (he ▸ hf') hz'
  obtain ⟨hzfun,hze⟩ := hg.function_of_trace ho hc hγ.order hd htrace.2.1 htrace.2.2 hf.1
  exact ⟨z',hf.1,hzfun,hze⟩

end Michael.Internal
