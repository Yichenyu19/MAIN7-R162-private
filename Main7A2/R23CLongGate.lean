import Main7A2.R22CDonorSeparation
import Main7A2.R20PureKernelClosed
import Main7A2.NonTightLongPhysicalGate

open Main7 Finset
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- All physical non-tight full long paths reduce to the last 4/3
certificate. The repeated-identity case is handled separately. -/
theorem r23c_long_gate_of_43 (hc : SevenCritical G)
    (c43 : NoOrbit false 4 3) : NonTightFullLongGate G := by
  intro x y z r s t hx hy hr hs hzlo hzhi htlo hthi hsum hxz hxt hys e ez e1 e2 e3
  have hxr : x ≠ r := by intro h; rw [h,hr] at hx; omega
  have hxs : x ≠ s := by intro h; rw [h,hs] at hx; omega
  have hyt : y ≠ t := by intro h; rw [← h,hy] at hthi; omega
  have hrt : r ≠ t := by intro h; rw [← h,hr] at hthi; omega
  have hrz : r ≠ z := by intro h; rw [← h,hr] at hzhi; omega
  have hsz : s ≠ z := by intro h; rw [← h,hs] at hzhi; omega
  have cert : NoOrbit (decide (z = t)) (G.degree z) (G.degree t) := by
    by_cases he : z = t
    · have hz3 : G.degree z = 3 := by rw [he]; rw [he] at hzlo; omega
      have ht3 : G.degree t = 3 := by rw [he] at hz3; exact hz3
      simpa [he,hz3,ht3] using noOrbit_same_3_3
    · simp only [he,decide_false]
      have hz : G.degree z = 3 ∨ G.degree z = 4 ∨ G.degree z = 5 := by omega
      have ht : G.degree t = 2 ∨ G.degree t = 3 := by omega
      rcases hz with hz | hz | hz <;> rcases ht with ht | ht
      · simpa [hz,ht] using r21b_noOrbit_distinct_3_2
      · simpa [hz,ht] using noOrbit_distinct_3_3
      · simpa [hz,ht] using r21c_noOrbit_distinct_4_2
      · simpa [hz,ht] using c43
      · simpa [hz,ht] using r22c_noOrbit_distinct_5_2
      · omega
  exact physical_path_of_certificate hc hx hy hzhi e ez e1 e2 e3
    hxr hxs hxt hxz hys hyt hrt hrz hsz cert

end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r23c_long_gate_of_43
