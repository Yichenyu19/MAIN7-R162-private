import Main7A2.R33CBCLocalSeparation
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r33c_B_charge_ge_two (hc : SevenCritical G)
    {y : V} (hyB : y ∈ clmzB G) :
    2 ≤ clmzCharge G y := by
  classical
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  obtain ⟨D,hD,hdata⟩ := B_three_real_clean hc eyx.symm hx hy
  let N := (G.neighborFinset y).erase x
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 eyx),
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency eyx
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hn,ha⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  have hsend (w : V) : clmzSend G y w = if w = x then 1 else 0 := by
    by_cases he : w = x
    · subst w
      simp [clmzSend,eyx,hy,hx]
    · by_cases e : G.Adj y w
      · have hm : w ∈ N := mem_erase.mpr ⟨he,(G.mem_neighborFinset y w).2 e⟩
        have hm' : w ∈ F := hFN.symm ▸ hm
        have h7 := (mem_filter.mp hm').2.1
        simp [clmzSend,e,hy,h7,he]
      · simp [clmzSend,e,he]
  have htotal : (∑ w, clmzSend G y w) = 1 := by
    simp_rw [hsend]
    simp
  have hr : (D.card : ℚ) ≤ ∑ w, clmzSend G w y := by
    calc
      _ = ∑ w ∈ D, clmzSend G w y := by
        rw [show (∑ w ∈ D, clmzSend G w y) = ∑ _w ∈ D, (1 : ℚ) from by
          apply sum_congr rfl
          intro w hw
          obtain ⟨e,hw7,hL⟩ := hdata w hw
          have hOne := clean_B_local_one hc hw7 hL hyB e.symm
          simp [clmzSend,e.symm,hw7,hL,hOne,hyB]]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => clmzSend_nonneg G w y)
  have hq : (3 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
  unfold clmzCharge
  rw [hy,htotal]
  norm_num
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r33c_B_charge_ge_two
