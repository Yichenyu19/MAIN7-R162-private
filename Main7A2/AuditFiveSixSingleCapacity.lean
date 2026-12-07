import Main7A2.AuditFiveSixDoubleProjection
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- After a single common-colour deletion at a real 5--6 root,
the kernel can lose at most one root incidence. At least two
nonroot neighbours of the five-side are full in this same kernel. -/
theorem five_six_single_kernel_capacity (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (c : Fin 7) (hc' : c ∈ commonPresent φ) :
    let H := φ.rootedRetention (univ.erase c)
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      4 ≤ F.degree x ∧ F.degree x ≤ 5 ∧
      3 ≤ F.degree y ∧ F.degree y ≤ 4 ∧
      8 ≤ F.degree x + F.degree y ∧
      (∀ v, H.degree v ≤ 6) ∧
      2 ≤ ((F.neighborFinset y).filter
        (fun w => F.degree w = 6 ∧ w ≠ x)).card := by
  classical
  dsimp only
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  have hk : K.card = 6 := by simp [K]
  obtain ⟨hcx,hcy⟩ := (mem_filter.mp hc').2
  have hm (v : V) (hn : ¬ φ.Missing v c) :
      φ.retainedMissing K v = φ.retainedMissing univ v := by
    ext d
    simp only [retainedMissing,mem_filter,K,mem_erase,mem_univ,and_true,true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun he => hn (he ▸ h),h⟩
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  have hdx := φ.degree_rootedRetention_add_missing K e x
  have hdy := φ.degree_rootedRetention_add_missing K e y
  rw [hm x hcx] at hdx
  rw [hm y hcy] at hdy
  simp only [true_or,or_true,ite_true] at ha hb hdx hdy
  change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at hdx
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdy
  have hHx : H.degree x = 5 := by omega
  have hHy : H.degree y = 4 := by omega
  have hcap : ∀ v, H.degree v ≤ 6 := by
    intro v
    have h := φ.degree_rootedRetention_add_missing K e v
    change H.degree v + (φ.retainedMissing K v).card = _ at h
    by_cases hvx : v = x
    · subst v; omega
    by_cases hvy : v = y
    · subst v; omega
    simp only [hvx,hvy,or_self,ite_false,Nat.add_zero] at h
    omega
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_edgeMinimalObstruction
    (retained_root_uncolourable hc e φ K) (retained_root_deleted_colourable φ K)
  change EdgeMinimalObstruction F K.card at hF
  have hf6 : EdgeMinimalObstruction F 6 := hk ▸ hF
  have fx : F.degree x ≤ H.degree x := SimpleGraph.degree_le_of_le hFH
  have fy : F.degree y ≤ H.degree y := SimpleGraph.degree_le_of_le hFH
  have hsum := hf6.adj_degree_sum_ge hroot
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  have hv := hf6.vizing_adjacency hfmax hroot.symm
  exact ⟨F,hFH,hf6,hroot,by omega,by omega,by omega,by omega,by omega,hcap,by omega⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_single_kernel_capacity
