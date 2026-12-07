import Main7A2.AuditR110ReadyReversal
import Main7A2.AuditR89OrdinaryJointLoss
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

theorem three_high_ordinary (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj x s) (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z) (dz : G.degree z ≤ 5)
    (w : Fin 3 → V) (hw : Function.Injective w)
    (f : ∀ i, (FanRoot G x s).Adj x (w i))
    (g : ∀ i, (FanRoot G x s).Adj z (w i)) : False := by
  classical
  have subset_common (φ : ProperEdgeColouring (FanRoot G x s) 7) :
      φ.retainedMissing univ z ⊆ commonPresent φ := by
    intro c h
    exact three_common_no_root_vacancy w f g hc e dx ds hzx hzs hn hw φ (mem_filter.mp h).2
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hc' := commonPresent_card hc e φ
  have hcard := card_le_card (subset_common φ)
  rw [remote_missing_card e hzx hzs φ] at hcard
  have dz5 : G.degree z = 5 := by omega
  obtain ⟨ψ,r,hr,hp⟩ := TwoProjection.ordinary_present hc hS e.symm ds dx hzs hzx dz5
  let η := flipRoot ψ
  have hR : (commonPresent η).card = 2 := by
    have h := commonPresent_card hc e η
    omega
  have he : η.retainedMissing univ z = commonPresent η :=
    eq_of_subset_of_card_le (subset_common η) (by rw [remote_missing_card e hzx hzs η,dz5,hR])
  have hrη : r ∈ commonPresent η := by
    obtain ⟨_,hs,hx⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_univ _,fun h => hx ((flipRoot_missing ψ x r).1 h),
      fun h => hs ((flipRoot_missing ψ s r).1 h)⟩
  exact hp ((flipRoot_missing ψ z r).1 (mem_filter.mp (he.symm ▸ hrη)).2)

/-- Actual common full-support count. Does not require the six
neighbour to be private to its five-owner. -/
theorem three_high_common_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj x s) (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z) (dz : G.degree z ≤ 5) :
    ((fullNeighbours G x).filter (G.Adj z)).card ≤ 2 := by
  classical
  let C := (fullNeighbours G x).filter (G.Adj z)
  by_contra hh
  change ¬ C.card ≤ 2 at hh
  have hc3 : 3 ≤ C.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset V).card < C.card by simp; omega)
  have hab : a ≠ b := fun he => hba (by simp [he])
  obtain ⟨d,hd,hdab⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset V).card < C.card by rw [card_pair hab]; omega)
  have had : a ≠ d := fun he => hdab (by simp [he])
  have hbd : b ≠ d := fun he => hdab (by simp [he])
  let w : Fin 3 → V := fun i => if i = 0 then a else if i = 1 then b else d
  have hw : Function.Injective w := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [w]
  have hmem (i : Fin 3) : w i ∈ C := by fin_cases i <;> simp [w,ha,hb,hd]
  have f (i : Fin 3) : (FanRoot G x s).Adj x (w i) := by
    obtain ⟨h,ez⟩ := mem_filter.mp (hmem i)
    obtain ⟨ex,dd⟩ := (mem_fullNeighbours G x (w i)).1 h
    have hws : w i ≠ s := by intro he; rw [he,ds] at dd; omega
    exact (fanRoot_adj_of_ne ex.symm ex.ne.symm hws).symm
  have g (i : Fin 3) : (FanRoot G x s).Adj z (w i) := by
    obtain ⟨h,ez⟩ := mem_filter.mp (hmem i)
    exact fanRoot_adj_of_ne ez hzx hzs
  exact three_high_ordinary hc hS e dx ds hzx hzs hn dz w hw f g

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.three_high_ordinary
#print axioms Main7A2.AuditSpecial.ProtectedRouting.three_high_common_bound
