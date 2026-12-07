import Main7A2.Lean2EqualityReceiptBoundsLight
import Main7A2.Lean2R143BoundedKernelLight

open Finset Main7 Main7A2.Lean2R143
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean0R150
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The retained 13-vertex profile is impossible if the two quartic
rows overlap at most twice. Six-criticality gives four mutually
distinct private supports for the two cubics, outside both quartic rows. -/
theorem two_quartic_critical_impossible (hc : SixCritical H)
    (a x b c : V) (ha : H.degree a=4) (hx : H.degree x=4)
    (hb : H.degree b=3) (hcv : H.degree c=3) (hbc : b≠c)
    (hQ : (KernelLight.Q H).card=9)
    (hfull : ∀ v, H.degree v≤4 → ∀ q, H.Adj v q → q∈KernelLight.Q H)
    (hax : (H.neighborFinset a∩H.neighborFinset x).card≤2) : False := by
  classical
  obtain ⟨p,q,hpq,ebp,ebq,dp,dq,hp,hq⟩ :=
    Main7A2.Lean2Equality.Physical.loose_cubic_private_pair hc hb (by
      have hN : (H.neighborFinset b).filter (fun q => H.degree q=6) = H.neighborFinset b := by
        ext q
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        exact ⟨And.left,fun e => ⟨e,(mem_filter.mp (hfull b (by omega) q e)).2⟩⟩
      change ((H.neighborFinset b).filter (fun q => H.degree q=6)).card=3
      rw [hN,H.card_neighborFinset_eq_degree,hb])
  obtain ⟨r,s,hrs,ecr,ecs,dr,ds,hr,hs⟩ :=
    Main7A2.Lean2Equality.Physical.loose_cubic_private_pair hc hcv (by
      have hN : (H.neighborFinset c).filter (fun q => H.degree q=6) = H.neighborFinset c := by
        ext q
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        exact ⟨And.left,fun e => ⟨e,(mem_filter.mp (hfull c (by omega) q e)).2⟩⟩
      change ((H.neighborFinset c).filter (fun q => H.degree q=6)).card=3
      rw [hN,H.card_neighborFinset_eq_degree,hcv])
  let P : Finset V := {p,q}
  let R : Finset V := {r,s}
  let U := H.neighborFinset a ∪ H.neighborFinset x
  have hP : P.card=2 := by simp [P,hpq]
  have hR : R.card=2 := by simp [R,hrs]
  have hPu : ∀ v∈P, H.Adj b v ∧ ∀ w, H.degree w≤4 → H.Adj v w → w=b := by
    intro v hv
    simp only [P,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨ebp,hp⟩
    · exact ⟨ebq,hq⟩
  have hRu : ∀ v∈R, H.Adj c v ∧ ∀ w, H.degree w≤4 → H.Adj v w → w=c := by
    intro v hv
    simp only [R,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨ecr,hr⟩
    · exact ⟨ecs,hs⟩
  have hPR : Disjoint P R := by
    apply disjoint_left.mpr
    intro v hv hw
    exact hbc ((hPu v hv).2 c (by omega) (hRu v hw).1.symm).symm
  have hPU : Disjoint P U := by
    apply disjoint_left.mpr
    intro v hv hw
    rcases mem_union.mp hw with h|h
    · have he := (hPu v hv).2 a (by omega) ((H.mem_neighborFinset a v).1 h).symm
      rw [he] at ha
      omega
    · have he := (hPu v hv).2 x (by omega) ((H.mem_neighborFinset x v).1 h).symm
      rw [he] at hx
      omega
  have hRU : Disjoint R U := by
    apply disjoint_left.mpr
    intro v hv hw
    rcases mem_union.mp hw with h|h
    · have he := (hRu v hv).2 a (by omega) ((H.mem_neighborFinset a v).1 h).symm
      rw [he] at ha
      omega
    · have he := (hRu v hv).2 x (by omega) ((H.mem_neighborFinset x v).1 h).symm
      rw [he] at hx
      omega
  have hU : 6≤U.card := by
    have hh := card_union_add_card_inter (H.neighborFinset a) (H.neighborFinset x)
    rw [H.card_neighborFinset_eq_degree,H.card_neighborFinset_eq_degree,ha,hx] at hh
    change U.card+_ = _ at hh
    omega
  have hsub : P∪R∪U⊆KernelLight.Q H := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact hfull b (by omega) v (hPu v h).1
      · exact hfull c (by omega) v (hRu v h).1
    · rcases mem_union.mp h with h|h
      · exact hfull a (by omega) v ((H.mem_neighborFinset a v).1 h)
      · exact hfull x (by omega) v ((H.mem_neighborFinset x v).1 h)
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hPU,hRU⟩),
    card_union_of_disjoint hPR,hP,hR,hQ] at hcount
  omega

end Main7A2.Lean0R150
#print axioms Main7A2.Lean0R150.two_quartic_critical_impossible
