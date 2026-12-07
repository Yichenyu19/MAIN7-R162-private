import Main7A2.R34CSpecialBudget

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The C witness may be reselected to use a specified adjacent cubic. -/
theorem C_has_other_low {x y : V} (hx : G.degree x = 3)
    (hy : y ∈ clmzC G) :
    ∃ z, x ≠ z ∧ G.Adj y z ∧ G.degree z ≤ 5 := by
  obtain ⟨_,u,v,huv,eyu,hu,eyv,hv⟩ := (mem_clmzC G y).1 hy
  by_cases h : x = u
  · exact ⟨v,h.trans_ne huv,eyv,hv⟩
  · exact ⟨u,h,eyu,by omega⟩

theorem small_C_group_donors (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 4) (hsx : s ≠ x) (eys : G.Adj y s) :
    ∃ D : Finset V, 2 + ((clmzC G).filter (G.Adj x)).card ≤ D.card ∧
      ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  let N := ((G.neighborFinset y).erase x).erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hsN,card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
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
    exact mem_erase.mpr ⟨fun h => by rw [h] at hw7; omega,mem_erase.mpr ⟨hwx,hwN⟩⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  let D := N.filter (fun w => ¬ G.Adj x w)
  let S := N.filter (G.Adj x)
  let T := (clmzC G).filter (G.Adj x)
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro w hw hT
    obtain ⟨hwN,exw⟩ := mem_filter.mp hw
    obtain ⟨hC,_⟩ := mem_filter.mp hT
    obtain ⟨hws,hwx,eyw⟩ := data w hwN
    obtain ⟨z,hxz,ewz,hz⟩ := C_has_other_low hx hC
    have hyz : y ≠ z := by intro h; rw [← h,hy] at hz; omega
    exact special_no_remote_le_five hc hxy hx hy (by omega) hsx hz hwx.symm hxz hyz hws
      eys eyw ewz.symm
  have hsubST : S ∪ T ⊆ G.neighborFinset x := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact (G.mem_neighborFinset x w).2 (mem_filter.mp h).2
    · exact (G.mem_neighborFinset x w).2 (mem_filter.mp h).2
  have hST := card_le_card hsubST
  rw [card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree,hx] at hST
  have hpart := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + D.card = N.card at hpart
  have hD : 2 + T.card ≤ D.card := by omega
  refine ⟨D,hD,?_⟩
  intro w hw
  obtain ⟨hwN,hnx⟩ := mem_filter.mp hw
  obtain ⟨hws,hwx,eyw⟩ := data w hwN
  have hwF : w ∈ F := hFN.symm ▸ hwN
  have hw7 := (mem_filter.mp hwF).2.1
  refine ⟨eyw,hw7,card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
  have hxz : x ≠ z := by intro h; subst z; exact hnx ewz.symm
  have hyz : y ≠ z := by intro h; subst z; omega
  exact special_no_remote_le_five hc hxy hx hy (by omega) hsx hzle hwx.symm hxz hyz hws
    eys eyw ewz.symm


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.small_C_group_donors
