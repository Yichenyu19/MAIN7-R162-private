import Main7A2.AuditR85R66GoodKernel
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R66 ordinary-shared-six, first bound, reduced precisely to
the six-colour near-tight good-neighbour lemma. -/
theorem r85_shared_six_common_full_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hnear : NearGoodSix V)
    {s x y : V} (ex : G.Adj s x) (ey : G.Adj s y)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hyx : y ≠ x) :
    ((fullNeighbours G s).filter (G.Adj y)).card ≤ 1 := by
  classical
  have f : (FanRoot G s x).Adj s y :=
    (fanRoot_adj_of_ne ey.symm ey.ne.symm hyx).symm
  obtain ⟨φ,hφ⟩ := r84_shared_six_common_table hc hS ex hs hx hy hyx f
  let c := φ.colour f
  let H := φ.rootedRetention (univ.erase c)
  obtain ⟨F,hFH,hF,hroot,hcap,hgood⟩ := r85_single_good_kernel hc hnear ex hs hx φ c hφ
  have hHs := r85_present_retention_degree ex φ c (mem_filter.mp hφ).2.1
  have hHy := r85_present_retention_degree ex φ c
    (show ¬ φ.Missing y c from fun hm => hm f.symm (φ.symmetric f.symm))
  change H.degree s + 1 = G.degree s at hHs
  change H.degree y + 1 = G.degree y at hHy
  let A := (fullNeighbours G s).filter (G.Adj y)
  have hgoodN : GoodSixSlots F s x ⊆ H.neighborFinset s := by
    intro w hw
    exact (H.mem_neighborFinset s w).2 (hFH ((F.mem_neighborFinset s w).1 (mem_filter.mp hw).1))
  have hxN : x ∈ H.neighborFinset s := (H.mem_neighborFinset s x).2 (hFH hroot)
  have hxgood : x ∉ GoodSixSlots F s x := fun h => (mem_filter.mp h).2.1 rfl
  have aux {w : V} (hw : w ∈ A) : w ∈ H.neighborFinset s ∧ w ≠ x ∧ w ∉ GoodSixSlots F s x := by
    obtain ⟨hwf,eyw⟩ := mem_filter.mp hw
    obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwf
    have hws : w ≠ s := esw.ne.symm
    have hwx : w ≠ x := by intro h; rw [h,hx] at hw7; omega
    have hwy : w ≠ y := eyw.ne.symm
    let l : (FanRoot G s x).Adj s w := (fanRoot_adj_of_ne esw.symm hws hwx).symm
    let j : (FanRoot G s x).Adj w y := fanRoot_adj_of_ne eyw.symm hws hwx
    have hl : φ.colour l ≠ c := φ.proper l f hwy
    have hj : φ.colour j ≠ c := by
      intro h
      have he := φ.proper j.symm f.symm hws
      exact he ((φ.symmetric j.symm).trans (h.trans (φ.symmetric f)))
    have hsw : H.Adj s w := .inl ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
    have hwyH : H.Adj w y := .inl ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
    refine ⟨(H.mem_neighborFinset s w).2 hsw,hwx,?_⟩
    intro h
    obtain ⟨_,_,hwF,hremote⟩ := mem_filter.mp h
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hcapw := hcap w
    change H.degree w ≤ 6 at hcapw
    have hEq : F.degree w = H.degree w := by omega
    have hwyF := AuditTight.star_of_degree_eq hFH hEq hwyH
    have hyF := hremote y ey.ne.symm hyx hwyF
    have hyLe : F.degree y ≤ H.degree y := SimpleGraph.degree_le_of_le hFH
    omega
  have hA : A ⊆ H.neighborFinset s := fun w hw => (aux hw).1
  have hAx : x ∉ A := fun h => (aux h).2.1 rfl
  have hdis : Disjoint (insert x A) (GoodSixSlots F s x) := by
    apply disjoint_left.mpr
    intro w hw hG
    rcases mem_insert.mp hw with rfl | hw
    · exact hxgood hG
    · exact (aux hw).2.2 hG
  have hsub : insert x A ∪ GoodSixSlots F s x ⊆ H.neighborFinset s :=
    union_subset (insert_subset hxN hA) hgoodN
  have hcnt := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_insert_of_notMem hAx,SimpleGraph.card_neighborFinset_eq_degree] at hcnt
  change A.card ≤ 1
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r85_shared_six_common_full_bound
