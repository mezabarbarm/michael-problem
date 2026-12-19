module

public import Michael.Forcing.GroundRelativeLaverTableMaps

/-! # One master for the normalized tests of any internal family

For fixed widths f,g and old alphabet E, start with any internal
family A of raw names. The countable hull is closed under normalization
as well as the tests and selectors. This covers every name from A ∩ U,
without requiring the original name to be bounded or normalized, or
the slalom property to be forced by the greatest condition.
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

theorem groundLaverTestTable.hull_map (h : groundLaverTestTable P R t w I H)
    (hw : omegaSet w) (hp : groundProper P R w) {K D : M} (hk : functionOn K D) (S : M) (hc : embeds S w)
    (hpP : belongs p P) :
    ∃ U q, isSubset S U ∧ embeds U w ∧ belongs p U ∧ groundLaverTableClosed I H U ∧
      (∀ y x, belongs y U → graphAt K y x → belongs x U) ∧
      graphAt R q p ∧ groundMasterOn P R U q := by
  obtain ⟨A,F,ha,hf,hop⟩ := hp
  obtain ⟨B,hb⟩ := ground_union₂ A S
  obtain ⟨Kt,hKt⟩ := doubleton_exists K K
  obtain ⟨W,hW⟩ := ground_union₂ B Kt
  obtain ⟨X,hwX,_,_,ht,hcl⟩ := h.parameters hw W
  have hbX : isSubset B X := fun _ e => hwX _ ((hW _).mpr (.inl e))
  have hkX := hwX K ((hW K).mpr (.inr ((hKt K).mpr (.inl rfl))))
  have hmore := (groundClosedSets.transitive_eval hw ht).and hw (groundClosedSets.constant hw hkX)
  have haX : isSubset A X := fun _ e => hbX _ ((hb _).mpr (.inl e))
  have hsX : isSubset S X := fun _ e => hbX _ ((hb _).mpr (.inr e))
  obtain ⟨F',hf',hall⟩ := (hcl.and hw hmore).and hw (hop.enlarge hw ha hf haX)
  obtain ⟨K',hK⟩ := doubleton_exists p p
  obtain ⟨L,hL⟩ := ground_union₂ S K'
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
  obtain ⟨⟨hcls,hev,hcst⟩,hprop⟩ := hall U hu hcU hclosed
  obtain ⟨q,hq,hm⟩ := hprop p hpP hpU
  exact ⟨U,q,fun x hx => hU x ((he x).mpr (.inl hx)),hcU,hpU,hcls,
    fun y x hy hxy => hev K y x (hcst p hpU) hy hxy D hk,hq,hm⟩

variable [Countable M]

theorem groundProper.laver_normalized_hull (hp : groundProper P R w) (hw : omegaSet w)
    (hl : groundLaver P R w) (ho : forcingOrder P R t)
    (hE : groundLabelAlphabet w B E) (hf : groundWidth w f) (hg : groundWidth w g)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (A S : M) (hc : embeds S w) (hpP : belongs p P) :
    ∃ U q, isSubset S U ∧ embeds U w ∧ belongs p U ∧ graphAt R q p ∧
      groundMasterOn P R U q ∧
      ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
        ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
          groundSlalom (hG.embed ho w) (hG.embed ho g) (hG.interpret ho.preorder Y) →
          ∃ L, belongs L U ∧ groundSlalom w f L ∧
            ∀ i V S K, graphAt (hG.embed ho E) i V →
              graphAt (hG.interpret ho.preorder Y) i S →
              graphAt (hG.embed ho L) i K → ∀ y, belongs y V → belongs y S → belongs y K := by
  obtain ⟨C,X,I,hi⟩ := ho.laver_carrier w B
  obtain ⟨F,D,hF,hmap⟩ := hi.normalizer ho hw hE hf hg A
  obtain ⟨H,h⟩ := ground_laver_test_table P R t w I
  obtain ⟨U,q,hs,hc,hp,hcl,hclF,hq,hm⟩ := h.hull_map hw hp hF S hc hpP
  refine ⟨U,q,hs,hc,hp,hq,hm,?_⟩
  intro Y hyA hyU G hG hqG hy
  let _ := hG.zfc ho
  obtain ⟨x,hxF,hxI,N,hx,he⟩ := hmap Y hyA
  have hxU := hclF _ _ hyU hxF
  obtain ⟨_,hn,hclip⟩ := he G hG hy
  obtain ⟨_,_,hpk⟩ := hE.packets hw hg
  obtain ⟨L,hL,hL',hcov⟩ := h.master hcl hl ho hm hpk hf hsq N hx hxI hxU hG hqG hn
  refine ⟨L,hL,hL',?_⟩
  intro i V S K hV hS hK y hyv hys
  obtain ⟨Z,hZ,_⟩ := hn.1.entry (hy.1.domain hS)
  obtain ⟨V',S',hV',hS',hZ'⟩ := hclip _ _ hZ
  have he' : functionOn (hG.embed ho E) (hG.embed ho w) := by
    obtain ⟨C,hC⟩ := hE.1
    exact ⟨_,hG.embed_function ho hC⟩
  obtain rfl := he'.single hV hV'
  obtain rfl := hy.1.single hS hS'
  exact hcov i V Z K hV hZ hK y hyv ((hZ' y).mpr ⟨hyv,hys⟩)

end Michael.Internal
