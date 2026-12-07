import Main7A2.AuditR100FourStrongDistinct
import Main7A2.R68CMinFiveUnconditional
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r100_ordinary_five_matching (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y z : V} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hz : G.degree z = 5) (ex : G.Adj y x) (ez : G.Adj y z) : x = z := by
  classical
  by_contra hn
  let F := fullNeighbours G y
  let X := GoodPairSlots G x y
  let Z := GoodPairSlots G z y
  have hXF : X ⊆ F := filter_subset _ _
  have hZF : Z ⊆ F := filter_subset _ _
  have hX := r68c_nearGoodFiveFive_proved hc x y ex.symm hx hy
  have hZ := r68c_nearGoodFiveFive_proved hc z y ez.symm hz hy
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
      (fun v e h => r44c_no_tight45 G hc hS h hy e.symm) (by simpa using hw))
  rw [hy,hF3] at hcharge
  norm_num at hcharge
  have hpos := five_charge_strict_positive hc hx
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (subset_univ ({x,y}:Finset V))
    (fun v _ _ => hnon v)
  rw [sum_pair ex.ne.symm] at hsum
  have htotal := pure_charge_total_le_two (G := G) hS
  linarith


theorem r100_five_internal_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x : V} (hx : G.degree x = 5) (hn : ∀ v, G.Adj x v → G.degree v ≠ 5) :
    edgesBetween G (FiveVertices G) (FiveVertices G) ≤ ((FiveVertices G).card:ℤ)-1 := by
  classical
  let A := FiveVertices G
  have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hrow (y : V) (hy : y ∈ A) : neighboursIn G A y ≤ 1 := by
    rw [r35c_neighboursIn_card]
    have h : (A.filter (G.Adj y)).card ≤ 1 := card_le_one.mpr (fun u hu v hv =>
      r100_ordinary_five_matching hc hS (mem_filter.mp (mem_filter.mp hu).1).2
        (mem_filter.mp hy).2 (mem_filter.mp (mem_filter.mp hv).1).2
        (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    exact_mod_cast h
  have hx0 : neighboursIn G A x = 0 := by
    rw [r35c_neighboursIn_card]
    have he : A.filter (G.Adj x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hn v (mem_filter.mp hv).2 (mem_filter.mp (mem_filter.mp hv).1).2
    rw [he,card_empty]
    norm_num
  have hs := sum_le_sum (s := A.erase x) (fun y hy => hrow y (mem_erase.mp hy).2)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have hcard := card_erase_of_mem hxA
  unfold edgesBetween
  change (∑ y ∈ A, neighboursIn G A y) ≤ (A.card:ℤ)-1
  have he := sum_erase_add A (fun y => neighboursIn G A y) hxA
  rw [hx0,add_zero] at he
  change (∑ y ∈ A.erase x, neighboursIn G A y) ≤ ((A.erase x).card:ℤ) at hs
  have hpos := card_pos.mpr (show A.Nonempty from ⟨x,hxA⟩)
  omega
end Main7A2
#print axioms Main7A2.r100_ordinary_five_matching
#print axioms Main7A2.r100_five_internal_cap
