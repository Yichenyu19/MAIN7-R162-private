import Main7A2.AuditR80R66TripleSixExclusive
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]

/-- A five-owner with only two full neighbours cannot meet a
second five-owner, by VAL. -/
theorem r80_two_full_no_five (hc : SevenCritical G) {x y : W}
    (hf : (fullNeighbours G x).card = 2) (hy : G.degree y = 5) : ¬ G.Adj x y := by
  classical
  intro e
  have h := hc.vizing_adjacency e
  let A := (G.neighborFinset x).filter (fun w => G.degree w = 7 ∧ w ≠ y)
  change 8 ≤ G.degree y + A.card at h
  have hsub : A ⊆ fullNeighbours G x := by
    intro w hw
    obtain ⟨hwN,hw7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G x w).2 ⟨(G.mem_neighborFinset x w).1 hwN,hw7⟩
  have hh := card_le_card hsub
  omega

/-- The independent double-three-six tail of R66, Appendix P,
now closed on the actual low-excess domain without a mark-count
premise. Independence follows from the two-full-neighbour profile. -/
theorem r80_double_three_six_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) (ha : (FiveVertices G).card = 2)
    (hfull : ∀ a ∈ FiveVertices G, (fullNeighbours G a).card = 2)
    (hg : 0 < (degreeClass G 3).card) : False := by
  classical
  obtain ⟨x,hxF⟩ := card_pos.mp (show 0 < (FiveVertices G).card by omega)
  obtain ⟨y,hyF,hyx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset W).card < (FiveVertices G).card by simp [ha])
  have hyx' : y ≠ x := fun he => hyx (by simp [he])
  have hx5 := (mem_filter.mp hxF).2
  have hy5 := (mem_filter.mp hyF).2
  have hxy : ¬ G.Adj x y := r80_two_full_no_five hc (hfull x hxF) hy5
  let A := (degreeClass G 6).filter (G.Adj x)
  let B := (degreeClass G 6).filter (G.Adj y)
  have hcard (v : W) (hv : v ∈ FiveVertices G) :
      ((degreeClass G 6).filter (G.Adj v)).card = 3 := by
    have hv5 := (mem_filter.mp hv).2
    have hh := r68_five_six_full_partition hc hv5 (fun u _ => h4 u)
      (fun u e hu => r80_two_full_no_five hc (hfull v hv) hu e)
    have he : (degreeClass G 6).filter (G.Adj v) =
        (G.neighborFinset v).filter (fun u => G.degree u = 6) := by
      ext u
      rw [mem_filter,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
      tauto
    rw [he]
    have hf := hfull v hv
    omega
  have hA : A.card = 3 := hcard x hxF
  have hB : B.card = 3 := hcard y hyF
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨hs6,ex⟩ := mem_filter.mp hs
    obtain ⟨_,ey⟩ := mem_filter.mp ht
    exact r80_triple_six_exclusive hc hx5 hy5 hyx'.symm hxy
      ((mem_degreeClass G s 6).1 hs6) ex ey (by change 3 ≤ A.card; omega)
  have hsub : A ∪ B ⊆ MarkedSix G := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨hs6,ex⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hs6,x,hx5,ex.symm⟩
    · obtain ⟨hs6,ey⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hs6,y,hy5,ey.symm⟩
  have hmark := card_le_card hsub
  rw [card_union_of_disjoint hd,hA,hB] at hmark
  exact r77_double_three_six_tail hc hS h4 ha hfull (by omega) hg

/-- Four private five receivers imply no cubic owners at all.
The remaining no-cubic case is for the minimum-degree-five group. -/
theorem r80_four_receivers_no_cubics (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hp : (ActualFiveReceivers G).card = 4) :
    (degreeClass G 3).card = 0 := by
  by_contra hn
  exact r80_double_three_six_closed hc hS (r72_four_receivers_no_quartics hc hS hp)
    (r72_four_receivers_two_fives hc hS hp)
    (fun v hv => (r72_four_receivers_five_profile hc hS hp (mem_filter.mp hv).2).1)
    (by omega)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r80_two_full_no_five
#print axioms Main7A2.AuditSpecial.r80_double_three_six_closed
#print axioms Main7A2.AuditSpecial.r80_four_receivers_no_cubics
