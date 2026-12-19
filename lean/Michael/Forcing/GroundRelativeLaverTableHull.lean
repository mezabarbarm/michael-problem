module

public import Michael.Forcing.GroundRelativeLaverTableClosure

/-! # Simultaneous transfer through a single proper master

The ambient set of parameters can be arbitrarily large in the model.
One internally countable hull is chosen before testing any name or
passing to a generic. Only names whose codes belong to the prescribed
parameter set and hull are covered; no assertion about representing
arbitrary extension parameters by such codes is made.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}


variable [M ⊨ ZFC.theory] {B C D p q S : M}

theorem groundLaverTestTable.hull (h : groundLaverTestTable P R t w I H)
    (hw : omegaSet w) (hp : groundProper P R w) (S : M) (hc : embeds S w)
    (hpP : belongs p P) :
    ∃ U q, isSubset S U ∧ embeds U w ∧ belongs p U ∧ groundLaverTableClosed I H U ∧
      graphAt R q p ∧ groundMasterOn P R U q := by
  obtain ⟨A,F,ha,hf,hop⟩ := hp
  obtain ⟨B,hb⟩ := ground_union₂ A S
  obtain ⟨X,hbX,_,_,_,hcl⟩ := h.parameters hw B
  have haX : isSubset A X := fun _ e => hbX _ ((hb _).mpr (.inl e))
  have hsX : isSubset S X := fun _ e => hbX _ ((hb _).mpr (.inr e))
  obtain ⟨F',hf',hall⟩ := hcl.and hw (hop.enlarge hw ha hf haX)
  obtain ⟨K,hK⟩ := doubleton_exists p p
  obtain ⟨L,hL⟩ := ground_union₂ S K
  have he (x : M) : belongs x L ↔ belongs x S ∨ x = p :=
    (hL x).trans (or_congr_right (singleton_iff.mpr hK x))
  have hlX : isSubset L X := by
    intro x hx
    rcases (he _).mp hx with h|rfl
    · exact hsX _ h
    · exact haX _ (ha.1 _ hpP)
  obtain ⟨U,hU,hu,hcU,hclosed⟩ := hf'.close hw hlX
    (hw.indexSize.adjoin hc (fun _ e => (he _).mp e))
  have hpU := hU p ((he p).mpr (.inr rfl))
  obtain ⟨hcls,hprop⟩ := hall U hu hcU hclosed
  obtain ⟨q,hq,hm⟩ := hprop p hpP hpU
  exact ⟨U,q,fun x hx => hU x ((he x).mpr (.inl hx)),hcU,hpU,hcls,hq,hm⟩

variable [Countable M]

theorem groundLaverTestTable.master (h : groundLaverTestTable P R t w I H)
    (hcl : groundLaverTableClosed I H U) (hl : groundLaver P R w)
    (ho : forcingOrder P R t) (hm : groundMasterOn P R U q)
    (hpk : groundLabelPackets w B E g C D) (hf : groundWidth w f)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (N : GroundName P) (hx : groundLaverIndex x f g E N.val)
    (hxI : belongs x I) (hxU : belongs x U)
    {G : Set M} (hg : GroundGeneric P R G) (hq : q ∈ G)
    (hy : groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder N)) :
    ∃ A, belongs A U ∧ groundSlalom w f A ∧
      ∀ i V S K, graphAt (hg.embed ho E) i V →
        graphAt (hg.interpret ho.preorder N) i S →
        graphAt (hg.embed ho A) i K → ∀ y, belongs y V → belongs y S → belongs y K := by
  obtain ⟨T,J,he,hr⟩ := h.entry hxI
  obtain ⟨htU,_,hJ⟩ := hcl.2 _ _ _ hxU he
  exact hr.master ho N hx (hr.dense hl ho hpk hf hsq N hx) htU hJ hm hg hq hy

/-- The finite alphabet, width functions and name may be chosen after
the master has been obtained, provided their codes are in A ∩ U. -/
theorem groundProper.laver_hull (hp : groundProper P R w) (hw : omegaSet w)
    (hl : groundLaver P R w) (ho : forcingOrder P R t)
    (A S : M) (hc : embeds S w) (hpP : belongs p P) :
    ∃ U q, isSubset S U ∧ embeds U w ∧ belongs p U ∧ graphAt R q p ∧
      groundMasterOn P R U q ∧
      ∀ f g B E (N : GroundName P),
        belongs f A → belongs g A → belongs E A → belongs N.val A →
        belongs f U → belongs g U → belongs E U → belongs N.val U →
        groundLabelAlphabet w B E → groundWidth w f → groundWidth w g →
        (∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a) →
        ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
          groundSlalom (hg.embed ho w) (hg.embed ho g) (hg.interpret ho.preorder N) →
          ∃ L, belongs L U ∧ groundSlalom w f L ∧
            ∀ i V S K, graphAt (hg.embed ho E) i V →
              graphAt (hg.interpret ho.preorder N) i S →
              graphAt (hg.embed ho L) i K → ∀ y, belongs y V → belongs y S → belongs y K := by
  obtain ⟨B,hB,_⟩ := ground_product A A
  obtain ⟨I,hI,_⟩ := ground_product B B
  obtain ⟨H,h⟩ := ground_laver_test_table P R t w I
  obtain ⟨U,q,hs,hc,hp,hcl,hq,hm⟩ := h.hull hw hp S hc hpP
  refine ⟨U,q,hs,hc,hp,hq,hm,?_⟩
  intro f g C E N hfA hgA hEA hNA hfU hgU hEU hNU hE hf hg hsq G hG hqG hy
  obtain ⟨x,a,b,hx,ha,hb⟩ := groundLaverIndex.exists_code f g E N.val
  have hxI := (hI x).mpr ⟨a,(hB a).mpr ⟨f,hfA,g,hgA,ha⟩,b,(hB b).mpr ⟨E,hEA,N.val,hNA,hb⟩,hx⟩
  have hx' : groundLaverIndex x f g E N.val := ⟨a,b,hx,ha,hb⟩
  have hxU := hcl.1 x f g E N.val hxI hx' hfU hgU hEU hNU
  obtain ⟨_,_,hpk⟩ := hE.packets hw hg
  exact h.master hcl hl ho hm hpk hf hsq N hx' hxI hxU hG hqG hy

end Michael.Internal
