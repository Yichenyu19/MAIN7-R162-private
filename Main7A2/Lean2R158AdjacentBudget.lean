import Main7A2.AuditR100OrdinaryFiveMatching
import Main7A2.Lean1R143CoverageComplete
import Main7A2.AuditR81R66AppendixQClosed
import Main7A2.AuditR97DoubleQuarticBound
import Main7A2.Lean0R140DensityAudit
import Main7A2.R78CMainGateway

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equality at an adjacent endpoint makes all its three full
supports pure two-owner rows. No further discharging input. -/
theorem half_pair_pure_mixed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hcharge : clmzCharge G y = 1/2) :
    (fullNeighbours G y).card = 3 ∧
      ∀ w ∈ fullNeighbours G y, lowHits G w = {x,y} := by
  classical
  let F := fullNeighbours G y
  let B := GoodPairSlots G x y
  let A := GoodFiveSlots G y
  let M := MidFiveSlots G y
  let P := PNeighbours G y
  have hBF : B ⊆ F := filter_subset _ _
  have hB := r68c_nearGoodFiveFive_proved hc x y e hx hy
  change 3 ≤ B.card at hB
  have hF := card_le_card hBF
  have hC := r67_C_empty_low_excess hc hS
  have hBA : B ⊆ A := by
    intro w hw
    obtain ⟨hwF,hsub⟩ := mem_filter.mp hw
    have h := card_le_card hsub
    rw [card_pair e.ne] at h
    exact mem_filter.mpr ⟨hwF,h,by simp [hC]⟩
  have hA := card_le_card hBA
  have hF3 : 3 ≤ F.card := by omega
  have hA3 : 3 ≤ A.card := by omega
  have hI := r43c_ordinary_five_identity hc hS hy (fun v ev h => r44c_no_tight45 G hc hS h hy ev.symm)
  change clmzCharge G y = -1+(F.card:ℚ)/4+(A.card:ℚ)/4+(M.card:ℚ)/12+(P.card:ℚ)/2 at hI
  rw [hcharge] at hI
  have hnatQ : 3*(F.card:ℚ)+3*(A.card:ℚ)+M.card+6*P.card=18 := by linarith
  have hnat : 3*F.card+3*A.card+M.card+6*P.card=18 := by exact_mod_cast hnatQ
  have hF' : F.card = 3 := by omega
  have hP : P.card = 0 := by omega
  have hBF' : B = F := eq_of_subset_of_card_le hBF (by omega)
  refine ⟨hF',?_⟩
  intro w hw
  have hwB : w ∈ B := hBF'.symm ▸ hw
  have hsub : lowHits G w ⊆ ({x,y}:Finset V) := (mem_filter.mp (show w ∈ GoodPairSlots G x y from hwB)).2
  obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hmy : y ∈ lowHits G w := (mem_lowHits G w y).2 ⟨ew.symm,by omega⟩
  have hmx : x ∈ lowHits G w := by
    by_contra hn
    have he : lowHits G w = {y} := by
      ext u
      constructor
      · intro hu
        have hh := hsub hu
        simp only [mem_insert,mem_singleton] at hh ⊢
        exact hh.resolve_left (fun h => hn (h ▸ hu))
      · intro hu
        rw [mem_singleton] at hu
        subst u
        exact hmy
    have hPmem : w ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,y,hy,he⟩,ew⟩
    rw [card_eq_zero.mp hP] at hPmem
    simp at hPmem
  exact subset_antisymm hsub (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hmx
    · rw [mem_singleton] at hu
      rwa [hu])


theorem credit_nonnegative (q : V) : 0 ≤ FiveCredit G q := by
  unfold FiveCredit
  rw [r35c_neighboursIn_card]
  positivity

theorem mixed_credit_sum (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ v ∈ FiveVertices G, clmzCharge G v) + ((FiveVertices G).card:ℚ) =
      ((PureOwned G).card:ℚ) + ((MixedOwned G).card:ℚ)/2 := by
  have hi := five_credit_identity hc hS
    (fun _ _ hx hy e => r44c_no_tight45 G hc hS hy hx e.symm)
  rw [credit_partition] at hi
  have he (q : V) (hq : q ∈ MixedOwned G) : FiveCredit G q = 1/2 := by
    obtain ⟨h2,h1,_,_⟩ := r97_mixed_exact hc hS hq
    norm_num [FiveCredit,h2,h1]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hi
  linarith

def Dedicated (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  GoodPairSlots G x y ∪ GoodPairSlots G y x

theorem dedicated_card (hc : SevenCritical G) {x y : V}
    (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5) :
    3≤(Dedicated G x y).card :=
  (r68c_nearGoodFiveFive_proved hc x y e dx dy).trans
    (card_le_card (subset_union_left : GoodPairSlots G x y ⊆ _))

theorem dedicated_spec {x y q : V} (dx : G.degree x=5) (dy : G.degree y=5)
    (hq : q ∈ Dedicated G x y) :
    G.degree q=7 ∧ lowHits G q ⊆ {x,y} ∧ (G.Adj x q ∨ G.Adj y q) := by
  rcases mem_union.mp hq with h|h
  · obtain ⟨hF,hL⟩ := mem_filter.mp h
    obtain ⟨e,d⟩ := (mem_fullNeighbours G y q).1 hF
    exact ⟨d,hL,.inr e⟩
  · obtain ⟨hF,hL⟩ := mem_filter.mp h
    obtain ⟨e,d⟩ := (mem_fullNeighbours G x q).1 hF
    exact ⟨d,by simpa [pair_comm] using hL,.inl e⟩

theorem dedicated_subset_pure {x y : V} (dx : G.degree x=5) (dy : G.degree y=5) :
    Dedicated G x y ⊆ PureOwned G := by
  intro q hq
  obtain ⟨dq,hL,hA⟩ := dedicated_spec dx dy hq
  have hzero : (Low G).filter (G.Adj q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvL,ev⟩ := mem_filter.mp hv
    have dv := (mem_filter.mp hvL).2
    have hm := hL ((mem_lowHits G q v).2 ⟨ev,by omega⟩)
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> omega
  have hpos : 0 < ((FiveVertices G).filter (G.Adj q)).card := by
    apply card_pos.mpr
    rcases hA with e|e
    · exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dx⟩,e.symm⟩⟩
    · exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dy⟩,e.symm⟩⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G q 7).2 dq,
    by rw [r35c_neighboursIn_card,hzero]; simp⟩,by rw [r35c_neighboursIn_card]; exact_mod_cast hpos⟩

theorem dedicated_credit {x y q : V} (dx : G.degree x=5) (dy : G.degree y=5)
    (hq : q ∈ Dedicated G x y) : FiveCredit G q=1 := by
  have hp := dedicated_subset_pure dx dy hq
  have hpos := (mem_filter.mp hp).2
  have hzero := (mem_filter.mp (mem_filter.mp hp).1).2
  have hs := lowHits_split (G:=G) q
  have he : ((lowHits G q).card:ℚ) = (neighboursIn G (FiveVertices G) q:ℚ) := by
    exact_mod_cast (show ((lowHits G q).card:ℤ) = neighboursIn G (FiveVertices G) q by omega)
  unfold FiveCredit
  rw [he]
  exact div_self (by exact_mod_cast (ne_of_gt hpos))

theorem dedicated_disjoint_coverage {x y : V} (dx : G.degree x=5) (dy : G.degree y=5)
    (B : Finset V) (hB : B ⊆ FiveVertices G) (hx : x∉B) (hy : y∉B) :
    Disjoint (Dedicated G x y) (CoverageSupport (G:=G) B) := by
  apply disjoint_left.mpr
  intro q hq hc
  obtain ⟨_,hL,_⟩ := dedicated_spec dx dy hq
  obtain ⟨v,hv⟩ := card_pos.mp (mem_filter.mp hc).2
  obtain ⟨hvB,ev⟩ := mem_filter.mp hv
  have dv := (mem_filter.mp (hB hvB)).2
  have hm := hL ((mem_lowHits G q v).2 ⟨ev.symm,by omega⟩)
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact hx hvB
  · exact hy hvB

theorem pair_coverage_bound (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5) :
    let B := FiveVertices G \ ({x,y}:Finset V)
    ((Dedicated G x y).card:ℚ)-2+CoverageSurplus (G:=G) B ≤
      ∑ v ∈ FiveVertices G, clmzCharge G v := by
  classical
  dsimp only
  let A := FiveVertices G
  let B := A \ ({x,y}:Finset V)
  let D := Dedicated G x y
  let C := CoverageSupport (G:=G) B
  have hxy : ({x,y}:Finset V)⊆A := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,dx⟩
    · exact mem_filter.mpr ⟨mem_univ _,dy⟩
  have hcard := card_sdiff_add_card_eq_card hxy
  rw [card_pair e.ne] at hcard
  change B.card+2=A.card at hcard
  have hB : B⊆A := sdiff_subset
  have hx : x∉B := by simp [B]
  have hy : y∉B := by simp [B]
  have hd : Disjoint D C := dedicated_disjoint_coverage dx dy B hB hx hy
  have hdQ : D ⊆ degreeClass G 7 := fun q hq => (mem_degreeClass G q 7).2 (dedicated_spec dx dy hq).1
  have hcQ : C ⊆ degreeClass G 7 := filter_subset _ _
  have hs := sum_le_sum_of_subset_of_nonneg (f := FiveCredit G)
    (union_subset hdQ hcQ) (fun q _ _ => credit_nonnegative q)
  rw [sum_union hd,sum_congr rfl (fun q hq => dedicated_credit dx dy hq),sum_const,nsmul_eq_mul,mul_one] at hs
  have hi := five_credit_identity hc hS (fun _ _ hx hy e => r44c_no_tight45 G hc hS hy hx e.symm)
  have hcardQ : (B.card:ℚ)+2=(A.card:ℚ) := by exact_mod_cast hcard
  change (D.card:ℚ)-2+((∑ q∈C,FiveCredit G q)-(B.card:ℚ)) ≤ _
  change (∑ v∈A,clmzCharge G v)+(A.card:ℚ)=_ at hi
  linarith

end Main7A2.Lean2R158
#print axioms Main7A2.Lean2R158.half_pair_pure_mixed
#print axioms Main7A2.Lean2R158.mixed_credit_sum
#print axioms Main7A2.Lean2R158.pair_coverage_bound
