module

public import Michael.Model.GroundDiagramState

/-!
# Starting the diagram at an arbitrary first projection

The first layer need not be trivial. Decide row zero in the long
order, then thin the prefix interpretation of this single label using
the Laver property of the first projected order. The common slalom and
master are chosen later. No simultaneous decision of a whole tail is
assumed, even at this first step.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w S L b B W n P R π Y g X N c : M} {ho : forcingOrder P R c}

theorem groundWordTables.diagram_seed (old : groundWordTables ho π S L w b B W X N Y)
    (hw : omegaSet w) (hl : preorderOn S L) (hb : belongs b S)
    (ht : groundDecisionTable L b w B W) (hπ : GroundProjection π S L P R)
    (hlav : groundLaver P R w) (hg : groundWidth w g) (hn : belongs n w) :
    ∃ r q M₀, belongs r S ∧ belongs q P ∧ groundSlalom w g M₀ ∧
      ∀ U H p, belongs r U → groundMasterOn P R U p → graphAt R p q →
        (∀ i X Y, graphAt M₀ i X → graphAt H i Y → isSubset X Y) →
        ∃ V, groundDiagramState w U S L b B W H n P R π Y p V := by
  obtain ⟨r,z,_,hr⟩ := (ht n hn).2 _ (hl.1 _ hb)
  have hrS := (hl.2.1 _ _ hr.1).1
  have hrX := (old.dom _).mpr hr.1
  obtain ⟨a,ha,hra,_⟩ := hπ.graph.2 r hrS
  obtain ⟨T,hT,_⟩ := old.tables.entry hrX
  obtain ⟨hdec,hfin⟩ := old.finite r a T hra hT
  obtain ⟨q,M₀,hqa,hs,hposs⟩ := hlav.slalom ha hdec hfin hg
  have hq := (ho.preorder.2.1 _ _ hqa).1
  have hz (K : M) (hK : graphAt M₀ n K) : belongs z K := by
    obtain ⟨d,y,hdq,hd⟩ := (hdec n hn).2 q hqa
    obtain ⟨x,hx,_⟩ := old.graph.entry hrX
    let V : GroundName P := ⟨x,old.name _ _ hx⟩
    have hv : ho.decidesValue d V n y :=
      (old.exactAt r V hx T hT d (ho.preorder.2.1 _ _ hdq).1 n hn y hd.2.1).mp hd.2.2
    obtain ⟨s,_,hsr,_,_,hsy⟩ := old.reflect (N := V) hπ hl hw hra hx hn hd.1 hv
    obtain rfl := (ht n hn).1 _ _ _ _ hr hsy ⟨s,hsr,hl.1 _ (hl.2.1 _ _ hsr).1⟩
    exact (hposs n K hK _).mpr ⟨d,hdq,hd.2⟩
  obtain ⟨D,hD'⟩ := doubleton_exists r r
  have hD := singleton_iff.mpr hD'
  have hDS : isSubset D S := fun y hy => ((hD y).mp hy).symm ▸ hrS
  obtain ⟨V,hV⟩ := ground_thread ho.preorder hπ.graph hDS
  refine ⟨r,q,M₀,hrS,hq,hs,?_⟩
  intro U H p hru hm hpq hsub
  refine ⟨V,D,(ho.preorder.2.1 _ _ hpq).1,hm,hDS,
    fun y hy => ((hD y).mp hy).symm ▸ hru,?_,hV,?_,?_⟩
  · intro u hup
    exact ⟨r,(hD r).mpr rfl,a,hra,u,ho.preorder.1 _ (ho.preorder.2.1 _ _ hup).1,
      ho.preorder.2.2 _ _ _ hup (ho.preorder.2.2 _ _ _ hpq hqa)⟩
  · intro u y hup huy
    obtain rfl := (hD y).mp (hV.entry huy).2
    refine ⟨T,hT,?_⟩
    intro i hi K hK t s hd
    obtain ⟨K₀,hK₀,_⟩ := hs.1.entry hi
    exact hsub i K₀ K hK₀ hK s ((hposs i K₀ hK₀ s).mpr
      ⟨t,ho.preorder.2.2 _ _ _ hd.1 (ho.preorder.2.2 _ _ _ hup hpq),hd.2⟩)
  · intro K hK u y huy
    obtain rfl := (hD y).mp (hV.entry huy).2
    obtain ⟨K₀,hK₀,_⟩ := hs.1.entry hn
    exact ⟨z,hsub n K₀ K hK₀ hK z (hz _ hK₀),_,hl.1 _ hrS,hr⟩

end Michael.Internal
