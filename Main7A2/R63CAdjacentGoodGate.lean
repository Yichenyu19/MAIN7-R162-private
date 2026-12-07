import Main7A2.R63CGeneralTripleSix
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The original-graph, 5--5 instance of CLMZ 2.11 used in
A2 min5_dichotomy and d5_small_order. An explicit proof obligation. -/
def GoodPairSlots (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (fullNeighbours G y).filter (fun w => lowHits G w ⊆ {x,y})

def NearGoodFiveFive (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, G.Adj x y → G.degree x = 5 → G.degree y = 5 →
    3 ≤ (GoodPairSlots G x y).card

/-- The near-tight external input gives exactly the manuscript's
half-unit endpoint bound, using the already verified transfers. -/
theorem r63c_adjacent_five_half (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (1/2:ℚ) ≤ clmzCharge G y := by
  classical
  let F := fullNeighbours G y
  let B := GoodPairSlots G x y
  have hBF : B ⊆ F := filter_subset _ _
  have hB := hgood x y e hx hy
  change 3 ≤ B.card at hB
  have hF := card_le_card hBF
  have hC := r67_C_empty_low_excess hc hS
  have hBG : B ⊆ GoodFiveSlots G y := by
    intro w hw
    obtain ⟨hwF,hsub⟩ := mem_filter.mp hw
    have h := card_le_card hsub
    rw [card_pair e.ne] at h
    exact mem_filter.mpr ⟨hwF,h,by simp [hC]⟩
  have hG := card_le_card hBG
  have hid := r43c_ordinary_five_identity hc hS hy (fun v _ h => by have := hmin v; omega)
  have hFq : (3:ℚ) ≤ F.card := by exact_mod_cast (show 3 ≤ F.card by omega)
  have hGq : (3:ℚ) ≤ (GoodFiveSlots G y).card := by exact_mod_cast (show 3 ≤ (GoodFiveSlots G y).card by omega)
  have hm : (0:ℚ) ≤ (MidFiveSlots G y).card := by positivity
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  change (3:ℚ) ≤ (fullNeighbours G y).card at hFq
  linarith

/-- The induced five-degree graph has maximum degree one, conditional
only on the explicitly isolated good-neighbour input. -/
theorem r63c_five_induced_matching (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {x y z : V} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hz : G.degree z = 5) (ex : G.Adj y x) (ez : G.Adj y z) : x = z := by
  classical
  by_contra hn
  let F := fullNeighbours G y
  let X := GoodPairSlots G x y
  let Z := GoodPairSlots G z y
  have hXF : X ⊆ F := filter_subset _ _
  have hZF : Z ⊆ F := filter_subset _ _
  have hX := hgood x y ex.symm hx hy
  have hZ := hgood z y ez.symm hz hy
  change 3 ≤ X.card at hX
  change 3 ≤ Z.card at hZ
  have hNF : insert x (insert z F) ⊆ G.neighborFinset y := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact (G.mem_neighborFinset y v).2 ex
    · rcases mem_insert.mp hv with rfl | hv
      · exact (G.mem_neighborFinset y v).2 ez
      · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 hv).1
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hzF : z ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y z).1 h).2
    omega
  have hcap := card_le_card hNF
  rw [card_insert_of_notMem (show x ∉ insert z F by simp [hn,hxF]),
    card_insert_of_notMem hzF,SimpleGraph.card_neighborFinset_eq_degree,hy] at hcap
  have hF3 : F.card = 3 := by have := card_le_card hXF; omega
  have hEqX : X = F := eq_of_subset_of_card_le hXF (by omega)
  have hEqZ : Z = F := eq_of_subset_of_card_le hZF (by omega)
  have hprivate (w : V) (hw : w ∈ F) : (lowHits G w).card = 1 := by
    have hmX : w ∈ X := hEqX.symm ▸ hw
    have hmZ : w ∈ Z := hEqZ.symm ▸ hw
    have h1 : lowHits G w ⊆ ({x,y} : Finset V) := (mem_filter.mp (show w ∈ GoodPairSlots G x y from hmX)).2
    have h2 : lowHits G w ⊆ ({z,y} : Finset V) := (mem_filter.mp (show w ∈ GoodPairSlots G z y from hmZ)).2
    have he : lowHits G w = {y} := by
      ext v
      constructor
      · intro hv
        have hx' := h1 hv
        have hz' := h2 hv
        simp only [mem_insert,mem_singleton] at hx' hz' ⊢
        rcases hx' with rfl | h
        · exact hz'.resolve_left hn
        · exact h
      · intro hv
        rw [mem_singleton] at hv
        subst v
        exact (mem_lowHits G w y).2 ⟨((mem_fullNeighbours G y w).1 hw).1.symm,by omega⟩
    rw [he,card_singleton]
  have hcharge := clmzCharge_lower_disjoint G y F ∅ (disjoint_empty_right _) 1 0
    (fun w hw => by
      obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
      rw [five_full_private_net G hc hy h7 e (hprivate w hw)])
    (by simp) (fun w hw => five_net_outside_full_nonneg G hy
      (fun v _ h => by have := hmin v; omega) (by simpa using hw))
  rw [hy,hF3] at hcharge
  norm_num at hcharge
  have hpos := five_charge_strict_positive hc hx
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (subset_univ ({x,y}:Finset V))
    (fun v _ _ => hnon v)
  rw [sum_pair ex.ne.symm] at hsum
  have htotal := pure_charge_total_le_two (G := G) hS
  linarith

end Main7A2
#print axioms Main7A2.r63c_adjacent_five_half
#print axioms Main7A2.r63c_five_induced_matching
