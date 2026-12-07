import Main7A2.AuditFiveSixProtectedPayment
import Main7A2.AuditFanMigration
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Root migration along a retained six stem whose missing colour
is the other six stem. The migrated table has two retained six stems. -/
theorem five_six_migrate_protected (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.Missing s (φ.colour R.stemT)) :
    ∃ R' : TwoSixRoot G s y x t, Nonempty (TwoSixTable R') := by
  classical
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have f : (FanRoot G y x).Adj y s := hrev ▸ R.stemS
  have g : (FanRoot G y x).Adj y t := hrev ▸ R.stemT
  have hf : ρ.colour f = φ.colour R.stemS := rfl
  have hg : ρ.colour g = φ.colour R.stemT := rfl
  have hx : φ.Missing x (φ.colour R.stemS) := by
    by_contra hn
    exact hs (mem_filter.mpr ⟨mem_univ _,hn,fun h => h R.stemS rfl⟩)
  have hρx : ρ.Missing x (ρ.colour f) := by
    intro v ev he
    exact hx ((le_of_eq hrev.symm) ev) (he.trans hf)
  have hρs : ρ.Missing s (ρ.colour g) := by
    intro v ev he
    exact ht ((le_of_eq hrev.symm) ev) (he.trans hg)
  obtain ⟨ψ,hm,hfill,htfill⟩ := AuditMigration.migrate_two_spokes ρ R.edge.symm f g R.st.symm hρx hρs
  have ex : (FanRoot G y s).Adj y x :=
    fanRoot_spoke_iff.mpr ⟨R.edge.symm,R.sx.symm⟩
  have et : (FanRoot G y s).Adj y t :=
    fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp g).1,R.st.symm⟩
  have hnew := hfill ex
  have htnew := htfill et
  have hrev' : FanRoot G y s = FanRoot G s y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := s)]
  let χ : ProperEdgeColouring (FanRoot G s y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  let R' : TwoSixRoot G s y x t :=
    ⟨(fanRoot_adj_iff.mp R.stemS).1.symm,R.ds,R.dy,R.dx,R.dt,
      R.sx.symm,R.st.symm,R.tx.symm,hrev' ▸ ex,hrev' ▸ et⟩
  have hx' : χ.Missing s (χ.colour R'.stemS) := by
    intro v ev he
    exact hnew ((le_of_eq hrev'.symm) ev) he
  have ht' : χ.Missing s (χ.colour R'.stemT) := by
    intro v ev he
    exact htnew ((le_of_eq hrev'.symm) ev) he
  exact ⟨R',⟨⟨χ,fun h => (mem_filter.mp h).2.1 hx',
    fun h => (mem_filter.mp h).2.1 ht'⟩⟩⟩

theorem five_six_migrate_payment (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.Missing s (φ.colour R.stemT)) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  obtain ⟨R',⟨T⟩⟩ := five_six_migrate_protected hc R φ hs ht
  exact T.five_payment hc

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_migrate_protected
#print axioms Main7A2.AuditSpecial.five_six_migrate_payment
