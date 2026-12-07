import Main7A2.R49CCommonNeighbourBound
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- In the remaining F signature the two shared full supports
must be nonadjacent. This is weaker than closing F, but requires
no external common-neighbour theorem. -/
theorem r49c_F_shared_independent (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4)
    {p q w a : V} (hpq : p ≠ q) (hQ : degreeClass G 4 = {p,q})
    (hw : w ∈ fullNeighbours G p ∩ fullNeighbours G q)
    (ha : a ∈ fullNeighbours G p ∩ fullNeighbours G q)
    (hwa : w ≠ a) :
    ¬ G.Adj w a := by
  classical
  intro ewa
  have hp4 : G.degree p = 4 := (mem_degreeClass G p 4).1 (by rw [hQ]; simp)
  have hq4 : G.degree q = 4 := (mem_degreeClass G q 4).1 (by rw [hQ]; simp)
  obtain ⟨hwp,hwq⟩ := mem_inter.mp hw
  obtain ⟨hap,haq⟩ := mem_inter.mp ha
  obtain ⟨epw,hw7⟩ := (mem_fullNeighbours G p w).1 hwp
  have eqw := ((mem_fullNeighbours G q w).1 hwq).1
  have ha7 := ((mem_fullNeighbours G p a).1 hap).2
  obtain ⟨_,_,hZ,hg⟩ := r48c_F_terminal G hc hS hF hall
  let A := fullNeighbours G w
  let B := A ∩ fullNeighbours G p
  let C := A ∩ fullNeighbours G q
  have hA : 4 ≤ A.card := by
    have hval := hc.vizing_adjacency epw.symm
    let T := (G.neighborFinset w).filter (fun u => G.degree u = 7 ∧ u ≠ p)
    change 8 ≤ G.degree p + T.card at hval
    have hT : T ⊆ A := by
      intro v hv
      obtain ⟨hvN,hv7,_⟩ := mem_filter.mp hv
      exact (mem_fullNeighbours G w v).2 ⟨(G.mem_neighborFinset w v).1 hvN,hv7⟩
    have h := card_le_card hT
    omega
  have hB : B.card ≤ 2 := by
    have h := r49c_full_quartic_common_le_two hc eqw.symm hw7 hq4 epw.symm hpq.symm (by omega)
    have hsub : B ⊆ G.neighborFinset w ∩ G.neighborFinset p := by
      intro v hv
      obtain ⟨hvw,hvp⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset w v).2 ((mem_fullNeighbours G w v).1 hvw).1,
        (G.mem_neighborFinset p v).2 ((mem_fullNeighbours G p v).1 hvp).1⟩
    exact (card_le_card hsub).trans h
  have hC : C.card ≤ 2 := by
    have h := r49c_full_quartic_common_le_two hc epw.symm hw7 hp4 eqw.symm hpq (by omega)
    have hsub : C ⊆ G.neighborFinset w ∩ G.neighborFinset q := by
      intro v hv
      obtain ⟨hvw,hvq⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset w v).2 ((mem_fullNeighbours G w v).1 hvw).1,
        (G.mem_neighborFinset q v).2 ((mem_fullNeighbours G q v).1 hvq).1⟩
    exact (card_le_card hsub).trans h
  have hcover : B ∪ C = A := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hv | hv <;> exact (mem_inter.mp hv).1
    · intro hv
      have hv7 := ((mem_fullNeighbours G w v).1 hv).2
      obtain ⟨u,hu,huv⟩ := r48c_F_full_cover G hc hS hF hZ hg hv7
      rw [hQ,mem_insert,mem_singleton] at hu
      rcases hu with hu | hu
      · rw [hu] at huv
        exact mem_union_left _ (mem_inter.mpr ⟨hv,huv⟩)
      · rw [hu] at huv
        exact mem_union_right _ (mem_inter.mpr ⟨hv,huv⟩)
  have haA : a ∈ A := (mem_fullNeighbours G w a).2 ⟨ewa,ha7⟩
  have hI := card_pos.mpr (show (B ∩ C).Nonempty from
    ⟨a,mem_inter.mpr ⟨mem_inter.mpr ⟨haA,hap⟩,mem_inter.mpr ⟨haA,haq⟩⟩⟩)
  have hs := card_union_add_card_inter B C
  rw [hcover] at hs
  omega

end Main7A2
#print axioms Main7A2.r49c_F_shared_independent
