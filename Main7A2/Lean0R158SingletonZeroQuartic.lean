import Main7A2.Lean0R158SingletonPositive
import Main7A2.AuditR110ThreeHigh

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean0R147
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem singleton_no_quartic_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x)
    (hk : (degreeClass G 4).card=0) : False := by
  classical
  have h4 (v : V) : G.degree v≠4 := by
    intro h
    have hp := card_pos.mpr (show (degreeClass G 4).Nonempty from ⟨v,(mem_degreeClass G v 4).2 h⟩)
    omega
  by_cases h3 : 0<(degreeClass G 3).card
  · exact r77_single_five_no_quartic_closed hc hS h4 (by simp [singleton_five_set dx hfive]) h3
  · have hmin (v : V) : 5≤G.degree v := by
      have hl := r68_ordinary_min_degree hc hS v
      have hn3 : G.degree v≠3 := by
        intro h
        exact h3 (card_pos.mpr ⟨v,(mem_degreeClass G v 3).2 h⟩)
      have hn4 := h4 v
      omega
    exact r78c_min_five_small_density hc hS hmin Main7A2.Lean0R140.density_verified

theorem singleton_one_quartic_positive_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x)
    (hs : 0<((G.neighborFinset x).filter (fun v => G.degree v=6)).card)
    (hk : (degreeClass G 4).card=1) (hb : (MixedOwned G).card=3) : False := by
  classical
  obtain ⟨a,ha⟩ := card_eq_one.mp hk
  have da := (mem_degreeClass G a 4).1 (show a∈degreeClass G 4 by rw [ha]; simp)
  obtain ⟨s,hs'⟩ := card_pos.mp hs
  obtain ⟨hsN,ds⟩ := mem_filter.mp hs'
  have es := (G.mem_neighborFinset x s).1 hsN
  have hax : a≠x := by intro h; rw [h,dx] at da; omega
  have has : a≠s := by intro h; rw [h,ds] at da; omega
  have hsub : MixedOwned G ⊆ (fullNeighbours G x).filter (G.Adj a) := by
    intro q hq
    obtain ⟨hq7,_,_⟩ := mem_filter.mp hq
    obtain ⟨hl,hf,hm,_⟩ := r97_mixed_exact hc hS hq
    rw [r35c_neighboursIn_card,singleton_five_set dx hfive] at hf
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(({x}:Finset V).filter (G.Adj q)).card by omega)
    obtain ⟨hvx,ev⟩ := mem_filter.mp hv
    rw [mem_singleton.mp hvx] at ev
    rw [r35c_neighboursIn_card] at hm
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<((Low G).filter (G.Adj q)).card by omega)
    obtain ⟨huL,eu⟩ := mem_filter.mp hu
    have hu4 : G.degree u=4 := by
      have hd := (mem_filter.mp huL).2
      have hlo := r68_ordinary_min_degree hc hS u
      by_contra hn
      have hu3 : G.degree u=3 := by omega
      have he := r68_cubic_neighbour_private hc hS hu3 eu.symm
      rw [he,card_singleton] at hl
      omega
    have hua : u=a := by
      have h := (mem_degreeClass G u 4).2 hu4
      rw [ha,mem_singleton] at h
      exact h
    exact mem_filter.mpr ⟨(mem_fullNeighbours G x q).2 ⟨ev.symm,(mem_degreeClass G q 7).1 hq7⟩,hua ▸ eu.symm⟩
  have hcap := ProtectedRouting.three_high_common_bound hc hS es dx ds hax has
    (fun e => r44c_no_tight45 G hc hS da dx e.symm) (by omega)
  have hle := card_le_card hsub
  omega

end Main7A2.Lean0R158
#print axioms Main7A2.Lean0R158.singleton_no_quartic_impossible
#print axioms Main7A2.Lean0R158.singleton_one_quartic_positive_impossible
