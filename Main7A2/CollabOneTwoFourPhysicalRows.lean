import Main7A2.CollabOneTwoFourCanonicalPhysical
import Main7A2.CollabOneTwoFourRowBridge
open Main7 Finset Main7A2.AuditParity
noncomputable section
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def cleanMask4 (ec : Fin 4 ≃ CleanSix G) (v : V) : Fin 16 :=
  pack4 (decide (G.Adj v (ec 0 : V))) (decide (G.Adj v (ec 1 : V)))
    (decide (G.Adj v (ec 2 : V))) (decide (G.Adj v (ec 3 : V)))

theorem cleanMask4_bit (ec : Fin 4 ≃ CleanSix G) (v : V) (j : Fin 4) :
    (cleanMask4 ec v).val.testBit j.val=decide (G.Adj v (ec j : V)) := by
  unfold cleanMask4
  rcases pack4_bits (decide (G.Adj v (ec 0 : V))) (decide (G.Adj v (ec 1 : V)))
    (decide (G.Adj v (ec 2 : V))) (decide (G.Adj v (ec 3 : V))) with ⟨h0,h1,h2,h3⟩
  fin_cases j <;> simp [h0,h1,h2,h3]

theorem cleanMask4_degree (ec : Fin 4 ≃ CleanSix G) (v : V) :
    (maskDegree4 (cleanMask4 ec v):ℤ)=neighboursIn G (CleanSix G) v := by
  unfold cleanMask4
  rw [maskDegree4_pack (fun j => decide (G.Adj v (ec j : V)))]
  exact countTrue_adj_right (CleanSix G) ec v

theorem one_two_four_sorted_physical (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=4) :
    ∃ (t : Fin 3) (er : Fin 3 ≃ activeSix G) (ec : Fin 4 ≃ CleanSix G)
        (ew : Fin 4 ≃ degreeClass G 5),
      (∀ i j, decide (G.Adj (er i : V) (er j : V))=canonR4 t i j) ∧
      (∀ i j, decide (G.Adj (ec i : V) (ec j : V))=canonC4 t i j) ∧
      (∀ i j, decide (G.Adj (ew i : V) (ew j : V))=canonW4 t i j) ∧
      sortedR4Fun t (fun i => cleanMask4 ec (er i : V)) ∧
      sortedW4Fun t (fun i => cleanMask4 ec (ew i : V)) := by
  obtain ⟨t,er,ec,ew,hr,hc',hw⟩ := one_two_four_canonical_physical hc h2 hQ hbad h5
  let fr : Fin 3 → Fin 16 := fun i => cleanMask4 ec (er i : V)
  let fw : Fin 4 → Fin 16 := fun i => cleanMask4 ec (ew i : V)
  obtain ⟨hpr,hsr⟩ := sort_R4 t fr
  obtain ⟨hpw,hsw⟩ := sort_W4 t fw
  refine ⟨t,(sortRPerm4 t fr).trans er,ec,(sortWPerm4 t fw).trans ew,?_,hc',?_,hsr,hsw⟩
  · intro i j
    exact (hr _ _).trans (hpr i j)
  · intro i j
    exact (hw _ _).trans (hpw i j)

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_four_sorted_physical
