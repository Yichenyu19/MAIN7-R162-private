import Main7A2.CollabMinFiveLargeOrder
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A2 d5_small_order: the actual cut budget before any case split.
Q records omitted original full vertices, T omitted matched five-vertices.
The degree bound is stated on the actual deleted-matching host. -/
theorem small_kernel_cut_budget
    (density : KernelDensity V) (hcap : ∀ v, H.degree v ≤ 6)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6)
    (Q T : Finset V) (u : ℤ)
    (hex : inducedExcess H 5 univ ≤ 2 + u)
    (hdeg : ∀ v ∈ univ \ supportVertices F,
      (if v ∈ Q then (1:ℤ) else 0) - (if v ∈ T then (1:ℤ) else 0) ≤
      (H.degree v:ℤ) - 5) :
    (((univ \ supportVertices F).filter (· ∈ Q)).card:ℤ) +
      edgesBetween H (univ \ supportVertices F) (supportVertices F) +
      (1-u) ≤ (((univ \ supportVertices F).filter (· ∈ T)).card:ℤ) := by
  classical
  let B := univ \ supportVertices F
  have hB : univ \ B = supportVertices F := by
    ext v
    simp [B]
  have hd := kernel_support_density H density hcap hFH hF
  have hm := induced_mono H hFH (supportVertices F)
  have hcut := inducedExcess_sdiff H 5 B
  rw [hB] at hcut
  unfold cutPayment at hcut
  rw [hB] at hcut
  have hs := sum_le_sum (s := B) (fun v hv => hdeg v hv)
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  change ((B.filter (· ∈ Q)).card:ℤ) - ((B.filter (· ∈ T)).card:ℤ) ≤
    ∑ v ∈ B, ((H.degree v:ℤ)-5) at hs
  change ((B.filter (· ∈ Q)).card:ℤ) + edgesBetween H B (supportVertices F) +
    (1-u) ≤ ((B.filter (· ∈ T)).card:ℤ)
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.small_kernel_cut_budget
