import Main7A2.R71CReservedTerminal
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The exceptional six-set in the fixed A2 reserve argument. -/
def ReserveSixSet (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) (B : Finset V) : Prop :=
  B.card=6 ∧ q ∉ B ∧ (∀ v ∈ B, ∀ w ∈ B, ¬ G.Adj v w) ∧
    (B.filter (fun v => G.degree v=5)).card ≤ 1

/-- A high vertex with three full neighbours and a five-neighbour
has at most three degree-six neighbours. -/
theorem r71c_high_six_cap (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    {q b : V} (hq : G.degree q=7) (hthree : neighboursIn G (degreeClass G 7) q=3)
    (eb : G.Adj q b) (hb : G.degree b=5) :
    neighboursIn G (degreeClass G 6) q ≤ 3 := by
  have hp := r57c_min_five_partition hc hmin q
  rw [hq] at hp
  have hpos : 1 ≤ neighboursIn G (degreeClass G 5) q := by
    rw [r35c_neighboursIn_card]
    have hh := card_pos.mpr (show ((degreeClass G 5).filter (G.Adj q)).Nonempty from
      ⟨b,mem_filter.mpr ⟨(mem_degreeClass G b 5).2 hb,eb⟩⟩)
    omega
  omega

/-- There is at most one exceptional six-set at order thirteen. -/
theorem r71c_reserve_six_unique (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V=13) (ha : 3 ≤ (degreeClass G 5).card)
    {q b : V} (hq : G.degree q=7) (hthree : neighboursIn G (degreeClass G 7) q=3)
    (eb : G.Adj q b) (hb : G.degree b=5)
    {B D : Finset V} (hB : ReserveSixSet G q B) (hD : ReserveSixSet G q D) : B=D := by
  classical
  obtain ⟨hB6,hBq,hBind,hB5⟩ := hB
  obtain ⟨hD6,hDq,hDind,hD5⟩ := hD
  by_contra hne
  let I := B ∩ D
  let U := B ∪ D
  let C := univ \ U
  have hI : I.card ≤ 5 := by
    have hle := card_le_card (inter_subset_left : I ⊆ B)
    by_contra hn
    have he : I=B := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : B ⊆ D := he ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  have hUC := card_sdiff_add_card_eq_card (subset_univ U)
  change C.card+U.card=univ.card at hUC
  rw [card_univ,hn] at hUC
  have hUI := card_union_add_card_inter B D
  change U.card+I.card=B.card+D.card at hUI
  have hqC : q ∈ C := mem_sdiff.mpr ⟨mem_univ _,fun h => by
    rcases mem_union.mp h with h | h
    · exact hBq h
    · exact hDq h⟩
  have hrow (v : V) (hv : v ∈ I) : G.neighborFinset v ⊆ C := by
    intro w hw
    have e := (G.mem_neighborFinset v w).1 hw
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp h with h | h
    · exact hBind v (mem_inter.mp hv).1 w h e
    · exact hDind v (mem_inter.mp hv).2 w h e
  have hdeg (v : V) (hv : v ∈ I) : G.degree v ≤ C.card := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using card_le_card (hrow v hv)
  by_cases hi : I.card=0
  · have he : U=univ.erase q := by
      apply eq_of_subset_of_card_le
      · intro v hv
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro h
        subst v
        exact (mem_sdiff.mp hqC).2 hv
      · rw [card_erase_of_mem (mem_univ q),card_univ,hn]
        omega
    have hsub : degreeClass G 5 ⊆ B.filter (fun v => G.degree v=5) ∪ D.filter (fun v => G.degree v=5) := by
      intro v hv
      have hv5 := (mem_degreeClass G v 5).1 hv
      have hne : v ≠ q := by intro h; rw [h,hq] at hv5; omega
      have hm : v ∈ U := he.symm ▸ mem_erase.mpr ⟨hne,mem_univ v⟩
      rcases mem_union.mp hm with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hv5⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hv5⟩)
    have hh := card_le_card hsub
    have hc := card_union_le (B.filter (fun v => G.degree v=5)) (D.filter (fun v => G.degree v=5))
    omega
  have h4 : 4 ≤ I.card := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < I.card by omega)
    have hd := hdeg v hv
    have hlo := hmin v
    omega
  by_cases hi4 : I.card=4
  · have hsub : I ⊆ B.filter (fun v => G.degree v=5) := by
      intro v hv
      have hd := hdeg v hv
      have hlo := hmin v
      exact mem_filter.mpr ⟨(mem_inter.mp hv).1,by omega⟩
    have hh := card_le_card hsub
    omega
  have hi5 : I.card=5 := by omega
  have hC6 : C.card=6 := by omega
  let K := I.filter (fun v => G.degree v ≠ 5)
  have hsmall : (I.filter (fun v => G.degree v=5)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ inter_subset_left)).trans hB5
  have hpart := card_filter_add_card_filter_not (s := I) (fun v => G.degree v=5)
  change (I.filter (fun v => G.degree v=5)).card+K.card=I.card at hpart
  have hsub : K ⊆ (degreeClass G 6).filter (G.Adj q) := by
    intro v hv
    obtain ⟨hvI,hv5⟩ := mem_filter.mp hv
    have hd := hdeg v hvI
    have hlo := hmin v
    have hv6 : G.degree v=6 := by omega
    have he : G.neighborFinset v=C := eq_of_subset_of_card_le (hrow v hvI) (by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv6,hC6])
    exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,
      ((G.mem_neighborFinset v q).1 (he.symm ▸ hqC)).symm⟩
  have hh := card_le_card hsub
  have hcap := r71c_high_six_cap hc hmin hq hthree eb hb
  rw [r35c_neighboursIn_card] at hcap
  omega

end Main7A2
#print axioms Main7A2.r71c_high_six_cap
#print axioms Main7A2.r71c_reserve_six_unique
