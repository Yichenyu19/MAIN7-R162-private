import Main7A2.AuditR99TripleStrongClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R98's remaining half-unit profile now contradicts the real
double-six strong-arm theorem, without any circular receiver bound. -/
theorem r99_half_sigma_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ v ∈ FiveVertices G, clmzCharge G v) ≠ 1/2 := by
  classical
  intro hσ
  obtain ⟨y,hy,hy5,_,_,hs⟩ := r98_half_sigma_single hc hS hσ
  obtain ⟨u,hu,hF,_,_,_,_,_,_⟩ := r98_half_sigma_population hc hS hσ
  have huy : u = y := by
    have h : u ∈ FiveVertices G := by rw [hu]; simp
    rwa [hy,mem_singleton] at h
  subst u
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  change S.card = 2 at hs
  obtain ⟨x,h,hxh,hpair⟩ := card_eq_two.mp hs
  have hxS : x ∈ S := by rw [hpair]; simp
  have hhS : h ∈ S := by rw [hpair]; simp
  obtain ⟨hxN,hx6⟩ := mem_filter.mp hxS
  obtain ⟨hhN,hh6⟩ := mem_filter.mp hhS
  have eyx := (G.mem_neighborFinset y x).1 hxN
  have eyh := (G.mem_neighborFinset y h).1 hhN
  let R : TripleStrongRoot G x y h :=
    { edge := eyx.symm
      dx := hx6
      dy := hy5
      dh := hh6
      eh := eyh
      hx := hxh.symm
      arms := by
        intro w ew hwx hwh
        have hmin := critical_adj_degree_sum G hc ew
        have hmax := hc.max_degree_le w
        have h4 : G.degree w ≠ 4 := fun hd => r44c_no_tight45 G hc hS hd hy5 ew.symm
        have h5 : G.degree w ≠ 5 := by
          intro hd
          have hm : w ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hd⟩
          rw [hy,mem_singleton] at hm
          exact ew.ne hm.symm
        have h6 : G.degree w ≠ 6 := by
          intro hd
          have hm : w ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset y w).2 ew,hd⟩
          rw [hpair] at hm
          simp only [mem_insert,mem_singleton] at hm
          exact hm.elim hwx hwh
        have hw7 : G.degree w = 7 := by omega
        have hwF := (mem_fullNeighbours G y w).2 ⟨ew,hw7⟩
        rw [hF] at hwF
        have hL := (r97_mixed_exact hc hS hwF).2.2.1
        rw [r35c_neighboursIn_card] at hL
        obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((Low G).filter (G.Adj w)).card by omega)
        obtain ⟨hzL,ez⟩ := mem_filter.mp hz
        have hz4 := (mem_filter.mp hzL).2
        refine ⟨hw7,z,?_,?_,ez,hz4⟩
        · intro he
          rw [he,hx6] at hz4
          omega
        · intro he
          rw [he,hy5] at hz4
          omega }
  exact R.impossible hc

theorem r99_sigma_levels (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    let σ := ∑ v ∈ FiveVertices G, clmzCharge G v
    σ = 1 ∨ σ = 3/2 ∨ σ = 2 := by
  classical
  dsimp only
  obtain ⟨x,hx⟩ := r51c_five_exists G hc hS
  have hx5 := (mem_filter.mp hx).2
  have hq := sum_le_sum (s := FiveVertices G) (fun v hv => r94_five_quarter hc hS (mem_filter.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at hq
  have ha : (0:ℚ) < (FiveVertices G).card := by exact_mod_cast card_pos.mpr (show (FiveVertices G).Nonempty from ⟨x,hx⟩)
  have hpos : 0 < ∑ v ∈ FiveVertices G, clmzCharge G v := by linarith
  have hb := r97_exact_ordinary_budget hc hS
  have hz := r43c_ordinary_five_clean_le_one G hc hS hx5
  have hZ : (ActualClean G).card = 0 ∨ (ActualClean G).card = 1 := by omega
  have hN : (PrivateQuarticSupports G).card ≤ 4 := by
    have hh : (0:ℚ) ≤ (ActualClean G).card := by positivity
    have h : ((PrivateQuarticSupports G).card:ℚ) ≤ 4 := by linarith
    exact_mod_cast h
  have hNs : (PrivateQuarticSupports G).card = 0 ∨
      (PrivateQuarticSupports G).card = 1 ∨ (PrivateQuarticSupports G).card = 2 ∨
      (PrivateQuarticSupports G).card = 3 ∨ (PrivateQuarticSupports G).card = 4 := by omega
  have hn := r99_half_sigma_impossible hc hS
  rcases hZ with hz0 | hz0 <;> rcases hNs with hN0 | hN0 | hN0 | hN0 | hN0 <;>
    rw [hz0,hN0] at hb <;> norm_num at hb
  all_goals first
    | exact .inl (by linarith)
    | exact .inr (.inl (by linarith))
    | exact .inr (.inr (by linarith))
    | exact False.elim (hn (by linarith))
    | exfalso; linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_half_sigma_impossible
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_sigma_levels
