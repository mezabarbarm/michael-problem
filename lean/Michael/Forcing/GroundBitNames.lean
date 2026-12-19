module

public import Michael.Forcing.GroundReadFamilies
public import Michael.Forcing.GroundNameOperations
public import Michael.Forcing.GroundSmallName

/-! # Internal names associated with regular-valued bit tables -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBitName (P t X V y : M) : Prop :=
  groundName P y ∧ ∀ z p, graphAt y z p ↔
    ∃ i A, belongs i X ∧ checkedName P t i z ∧ graphAt V i A ∧ belongs p A

def groundBitNameF (P t X V y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let z := (Fin.last n).castSucc.castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc
  let A := Fin.last (n+3)
  groundNameF P y ⊓ allQ (allQ (iffQ
    (graphAtF y.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (exQ (exQ (belongsF i (l X) ⊓ (checkedNameF (l P) (l t) i z ⊓
      (graphAtF (l V) i A ⊓ belongsF p A)))))))

theorem realize_groundBitName (P t X V y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitNameF P t X V y).Realize e v ↔
      groundBitName (v P) (v t) (v X) (v V) (v y) := by
  simp only [groundBitNameF,groundBitName,allQ,iffQ,exQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_ex,realize_groundName,realize_belongs,realize_checkedName,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t X V y Y : M}

theorem ground_bits_name (ho : forcingOrder P R t) (hv : groundBits P R X V) :
    ∃ y, groundBitName P t X V y := by
  obtain ⟨J,F,hF,he⟩ := ground_function X (checkedNameF 0 1 2 3) ![P,t] (by
    intro i _
    simp only [realize_checkedName]
    exact checkedName_existsUnique ho.2.2.2.1 i)
  simp only [realize_checkedName] at he
  obtain ⟨U,hU,hJU⟩ := ground_name_pool (A := J) (P := P) (by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := hF.2 z hz
    exact ((he i hi z).mp hiz).is_name)
  obtain ⟨y,hy,hy'⟩ := ground_relation_name hU
    (exQ (exQ (belongsF 6 2 ⊓ (checkedNameF 0 1 6 4 ⊓
      (graphAtF 3 6 7 ⊓ belongsF 5 7))))) ![P,t,X,V]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_checkedName,realize_graphAt] at hy'
  refine ⟨y,hy,fun z p => (hy' z p).trans ⟨fun h => h.2.2,?_⟩⟩
  intro h
  obtain ⟨i,A,hi,hiz,hiA,hpA⟩ := h
  obtain ⟨z',hz',hiz',_⟩ := hF.1.2 i hi
  have hcheck := (he i hi z').mp hiz'
  have hzU : belongs z U := (hcheck.unique hiz) ▸ hJU z' hz'
  exact ⟨hzU,(hv.2 i A hiA).1.1 p hpA,i,A,hi,hiz,hiA,hpA⟩

theorem forcingOrder.bit_names (ho : forcingOrder P R t)
    (hY : ∀ V, belongs V Y → groundBits P R X V) :
    ∃ F, functionOn F Y ∧ ∀ V y, graphAt F V y → groundBitName P t X V y := by
  obtain ⟨F,hF,he⟩ := ground_uniformize Y (groundBitNameF 0 1 2 3 4) ![P,t,X] (by
    intro V hV
    simp only [realize_groundBitName]
    exact ground_bits_name ho (hY V hV))
  simp only [realize_groundBitName] at he
  exact ⟨F,hF,he⟩

theorem groundBitName.read_bits (hn : groundBitName P t X V y)
    (hv : groundBits P R X V) (ho : forcingOrder P R t)
    {G : Set M} (hg : GroundGeneric P R G) {J : hg.Extension ho.preorder}
    (hJ : ∀ u, belongs u J ↔ ∃ p ∈ G, u = hg.embed ho p) :
    groundReadBits (hg.embed ho X) J (hg.embed ho V) (hg.interpret ho.preorder ⟨y,hn.1⟩) := by
  let _ := hg.zfc ho
  intro a
  constructor
  · intro ha
    obtain ⟨p,hp,z,hzp,rfl⟩ := (hg.belongs_iff_entry ho.preorder a ⟨y,hn.1⟩).mp ha
    obtain ⟨i,A,hi,hiz,hiA,hpA⟩ := (hn.2 z p).mp hzp
    have hei : hg.interpret ho.preorder ⟨z,hn.1.child hzp⟩ = hg.embed ho i := by
      have e := hiz.unique (ho.checked i)
      exact congrArg (hg.interpret ho.preorder) (Subtype.ext e)
    rw [hei]
    exact ⟨(hg.embed_mem ho i X).mpr hi,hg.embed ho A,(hg.embed_graph ho V i A).mpr hiA,
      hg.embed ho p,(hJ _).mpr ⟨p,hp,rfl⟩,(hg.embed_mem ho p A).mpr hpA⟩
  · rintro ⟨_,A,hva,p,hpJ,hpA⟩
    obtain ⟨i,A,hiA,rfl,rfl⟩ := (hg.graph_embed_iff ho V a A).mp hva
    obtain ⟨p,hp,rfl⟩ := (hJ p).mp hpJ
    have hentry : graphAt y (ho.check i).val p := (hn.2 _ _).mpr
      ⟨i,A,hv.1.domain hiA,ho.checked i,hiA,(hg.embed_mem ho p A).mp hpA⟩
    exact (hg.belongs_iff_entry ho.preorder _ ⟨y,hn.1⟩).mpr
      ⟨p,hp,(ho.check i).val,hentry,rfl⟩

end Michael.Internal
