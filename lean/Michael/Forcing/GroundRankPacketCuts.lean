module

public import Michael.Forcing.GroundRankPackets

/-! # A single internal function of support bounds for the rank records -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundRankPacketCut (a β : M) : Prop :=
  ∃ N O A D b, groundRankPacket a N O A D b β

def groundRankPacketCutF (a β : Fin n) : Code n :=
  exQ (exQ (exQ (exQ (exQ (groundRankPacketF
    a.castSucc.castSucc.castSucc.castSucc.castSucc
    (Fin.last n).castSucc.castSucc.castSucc.castSucc
    (Fin.last (n+1)).castSucc.castSucc.castSucc
    (Fin.last (n+2)).castSucc.castSucc
    (Fin.last (n+3)).castSucc (Fin.last (n+4))
    β.castSucc.castSucc.castSucc.castSucc.castSucc)))))

theorem realize_groundRankPacketCut (a β : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankPacketCutF a β).Realize e v ↔ groundRankPacketCut (v a) (v β) := by
  simp only [groundRankPacketCutF,groundRankPacketCut,exQ,BoundedFormula.realize_ex,
    realize_groundRankPacket,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {a N O A D b β N' O' A' D' b' β' : M}

theorem groundRankPacket.inj (h : groundRankPacket a N O A D b β)
    (h' : groundRankPacket a N' O' A' D' b' β') :
    N = N' ∧ O = O' ∧ A = A' ∧ D = D' ∧ b = b' ∧ β = β' := by
  obtain ⟨u,v,z,hu,hv,hz,ha⟩ := h
  obtain ⟨u',v',z',hu',hv',hz',ha'⟩ := h'
  obtain ⟨eu,ev,ez⟩ := ha.inj ha'
  subst u'; subst v'; subst z'
  obtain ⟨eN,eA⟩ := hu.inj hu'
  obtain ⟨eO,eD⟩ := hv.inj hv'
  obtain ⟨eb,eβ⟩ := hz.inj hz'
  exact ⟨eN,eO,eA,eD,eb,eβ⟩

theorem groundRankPacketCut.unique (h : groundRankPacketCut a β)
    (h' : groundRankPacketCut a β') : β = β' := by
  obtain ⟨N,O,A,D,b,h⟩ := h
  obtain ⟨N',O',A',D',b',h'⟩ := h'
  exact (h.inj h').2.2.2.2.2

theorem functionOn.rank_packet_cuts {P R t X κ k r E F : M}
    (hF : functionOn F κ)
    (he : ∀ i a, graphAt F i a → ∃ Y, graphAt E i Y ∧ groundRankNameStage P R t X κ k r Y a) :
    ∃ ρ, functionGraph ρ κ κ ∧ ∀ i β, graphAt ρ i β →
      ∃ a, graphAt F i a ∧ groundRankPacketCut a β := by
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ groundRankPacketCutF 4 3)
  have eq (i β : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,κ] i) β) ↔
      ∃ a, graphAt F i a ∧ groundRankPacketCut a β := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundRankPacketCut]
    rfl
  obtain ⟨ρ,hρ,hρe⟩ := ground_definable_function κ κ φ ![F,κ]
    (fun i β => ∃ a, graphAt F i a ∧ groundRankPacketCut a β) eq (by
      intro i hi
      obtain ⟨a,hia,_⟩ := hF.entry hi
      obtain ⟨_,_,N,O,A,D,b,β,_,_,_,_,hβ,_,_,_,hp⟩ := he i a hia
      refine ⟨β,⟨a,hia,N,O,A,D,b,hp⟩,?_⟩
      rintro β' ⟨a',hia',hcut⟩
      have ea : a' = a := hF.single hia' hia
      subst a'
      exact hcut.unique ⟨N,O,A,D,b,hp⟩) (by
      rintro i _ β ⟨a,hia,hcut⟩
      obtain ⟨_,_,N,O,A,D,b,β',_,_,_,_,hβ',_,_,_,hp⟩ := he i a hia
      have eβ : β = β' := hcut.unique ⟨N,O,A,D,b,hp⟩
      exact eβ.symm ▸ hβ')
  exact ⟨ρ,hρ,fun i β hi => (hρe i ((show functionOn ρ κ from ⟨κ,hρ⟩).domain hi) β).mp hi⟩

end Michael.Internal
