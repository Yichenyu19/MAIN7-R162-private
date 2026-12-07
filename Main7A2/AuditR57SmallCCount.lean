import Main7A2.AuditR56BalancedChargeClosed
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem balanced_total_le_two (hS : defectSum G ≤ 2) :
    (∑ v, balancedCharge G v) ≤ 2 := by
  rw [balancedCharge_total]
  exact pure_charge_total_le_two hS

theorem balanced_subset_le_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (S : Finset V) : (∑ v ∈ S, balancedCharge G v) ≤ 2 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun v _ _ => balanced_charge_all_nonneg hc v)).trans (balanced_total_le_two hS)

theorem balanced_vertex_le_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (v : V) : balancedCharge G v ≤ 2 := by
  simpa using balanced_subset_le_two hc hS ({v} : Finset V)

theorem C_no_double_cubic_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x = 3) (hs : G.degree s = 3) (hy : G.degree y = 7)
    (hne : s ≠ x) (e : G.Adj x y) (f : G.Adj y s) : False := by
  have hyC := (mem_clmzC G y).2 ⟨hy,x,s,hne.symm,e.symm,hx,f,by omega⟩
  have h := r33c_small_C_charge hc e hx hy (by omega) (by omega) hne f
  rw [ite_eq_left hs] at h
  have hle := balanced_vertex_le_two hc hS y
  rw [balancedCharge_C G hyC] at hle
  have hp : 0 ≤ ∑ w, c5Supplement G w y :=
    sum_nonneg (fun w _ => c5Supplement_nonneg G w y)
  linarith

theorem small_C_clean_ge_multiplicity (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hyC : y ∈ clmzC G) (hs : G.degree s = 4) (eys : G.Adj y s) :
    ((G.neighborFinset x).filter (fun w => w ∈ clmzC G)).card + 2 ≤
      ((ActualClean G).filter (G.Adj y)).card := by
  classical
  have hy := ((mem_clmzC G y).1 hyC).1
  have hsx : s ≠ x := by intro e; rw [e,hx] at hs; omega
  let N := ((G.neighborFinset y).erase x).erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hsN,card_erase_of_mem hxN,
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have data (w : V) (hw : w ∈ N) : w ≠ s ∧ w ≠ x ∧ G.Adj y w := by
    obtain ⟨hws,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hw''⟩ := mem_erase.mp hw'
    exact ⟨hws,hwx,(G.mem_neighborFinset y w).1 hw''⟩
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨hwN,hw7,hwx⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun e => by rw [e,hs] at hw7; omega,
      mem_erase.mpr ⟨hwx,hwN⟩⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  have full (w : V) (hw : w ∈ N) : G.degree w = 7 :=
    (mem_filter.mp (show w ∈ F from hFN.symm ▸ hw)).2.1
  let T := (G.neighborFinset x).filter (fun w => w ∈ clmzC G)
  let A := (G.neighborFinset x).filter (fun w => w ∉ clmzC G)
  have hTA := card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun w => w ∈ clmzC G)
  change T.card + A.card = (G.neighborFinset x).card at hTA
  rw [SimpleGraph.card_neighborFinset_eq_degree,hx] at hTA
  let D := N.filter (fun w => w ∉ ActualClean G)
  let K := N.filter (fun w => w ∈ ActualClean G)
  have hDsub : D ⊆ A := by
    intro w hw
    obtain ⟨hwN,hwZ⟩ := mem_filter.mp hw
    have hw7 := full w hwN
    have hn : (lowHits G w).card ≠ 0 := by
      intro h
      exact hwZ (mem_filter.mpr ⟨mem_univ _,hw7,h⟩)
    obtain ⟨z,hz⟩ := card_ne_zero.mp hn
    have allx (v : V) (hv : v ∈ lowHits G w) : v = x := by
      by_contra h
      obtain ⟨ewv,hvle⟩ := (mem_lowHits G w v).1 hv
      obtain ⟨hws,hwx,eyw⟩ := data w hwN
      have hvy : y ≠ v := by intro he; rw [← he,hy] at hvle; omega
      exact special_no_remote_le_five hc hxy hx hy (by omega) hsx hvle
        hwx.symm (Ne.symm h) hvy hws eys eyw ewv.symm
    have hzx := allx z hz
    subst z
    have ewx := ((mem_lowHits G w x).1 hz).1
    have hnC : w ∉ clmzC G := by
      intro h
      obtain ⟨_,a,b,hab,ewa,ha,ewb,hb⟩ := (mem_clmzC G w).1 h
      have ea := allx a ((mem_lowHits G w a).2 ⟨ewa,by omega⟩)
      have eb := allx b ((mem_lowHits G w b).2 ⟨ewb,hb⟩)
      exact hab (ea.trans eb.symm)
    exact mem_filter.mpr ⟨(G.mem_neighborFinset x w).2 ewx.symm,hnC⟩
  have hD := card_le_card hDsub
  have hpart := card_filter_add_card_filter_not (s := N) (fun w => w ∈ ActualClean G)
  change K.card + D.card = N.card at hpart
  have hKsub : K ⊆ (ActualClean G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨hwN,hwZ⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwZ,(data w hwN).2.2⟩
  have hK := card_le_card hKsub
  change T.card + 2 ≤ ((ActualClean G).filter (G.Adj y)).card
  omega


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.balanced_total_le_two
#print axioms Main7A2.AuditSpecial.balanced_subset_le_two
#print axioms Main7A2.AuditSpecial.balanced_vertex_le_two
#print axioms Main7A2.AuditSpecial.C_no_double_cubic_low_excess
#print axioms Main7A2.AuditSpecial.small_C_clean_ge_multiplicity
