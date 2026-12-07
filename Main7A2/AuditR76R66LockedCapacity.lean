import Main7A2.AuditR76R66LockedSlots
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open NearOrbit AuditReceiver AuditTight
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rootSlots_sum_le {x y : V} (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (U : Finset V) (hU : ∀ v ∈ U, v ≠ x ∧ v ≠ y) :
    (∑ v ∈ U, (rootSlots φ γ v).card) ≤ 6 := by
  classical
  have hpair : (↑U : Set V).PairwiseDisjoint (rootSlots φ γ) := by
    intro a ha b hb hab
    exact rootSlots_disjoint hc φ hpx hpy (hU a ha).1 (hU a ha).2
      (hU b hb).1 (hU b hb).2 hab
  have hsub : U.biUnion (rootSlots φ γ) ⊆ (univ : Finset (Fin 7)).erase γ := by
    intro m hm
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hm
    exact rootSlots_subset φ γ a hm
  have h := card_le_card hsub
  rw [card_biUnion hpair] at h
  simpa using h

theorem remote_missing_card {x y z : V} (e : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    (φ.retainedMissing univ z).card = 7 - G.degree z := by
  have h := φ.degree_add_fanMissing e z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at h
  omega

namespace LockedRoot
variable {x y s : V} (R : LockedRoot G x y s)
include R

theorem tip_card_le (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    7 - G.degree s ≤ (rootSlots φ γ s).card := by
  rw [← remote_missing_card R.root R.sx R.sy φ]
  apply card_le_card
  intro m hm
  exact (mem_rootSlots φ γ s m).2 (R.tip_missing_link hc φ hpx hpy (mem_filter.mp hm).2)

theorem vacant_unique (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z t : V} (A : LockedRemote G x y s z) (B : LockedRemote G x y s t)
    (hz : φ.Missing z γ) (ht : φ.Missing t γ) : z = t := by
  classical
  by_contra hne
  have h1 := R.vacant_slots_four hc φ hpx hpy A hz
  have h2 := R.vacant_slots_four hc φ hpx hpy B ht
  have h := rootSlots_sum_le hc φ hpx hpy ({z,t}:Finset V) (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨A.zx,A.zy⟩
    · exact ⟨B.zx,B.zy⟩)
  simp [hne] at h
  omega

/-- When an exceptional vacancy already exists, every nonlinked
vacancy elsewhere is forced to meet that SAME physical exceptional
endpoint and has its fixed arm colour. -/
theorem exception_link (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z t : V} (A : LockedRemote G x y s z) (B : LockedRemote G x y s t)
    (hzt : z ≠ t) (hz : φ.Missing z γ) (ht : ¬ φ.Missing t γ)
    (htm : φ.Missing t m) (hn : ¬ RootSlot φ γ t m) :
    m = φ.colour A.leg ∧ (φ.twoColour m γ).Reachable t z := by
  classical
  have hmg : m ≠ γ := fun h => ht (h ▸ htm)
  obtain ⟨hx',hy',ht'⟩ := R.create_vacancy hc φ hpx hpy ht htm hn
  have hl : (φ.twoColour m γ).Reachable t z := by
    by_contra h
    have hz' := (φ.missing_kempeSwap_of_not_reachable m γ γ t z h).2 hz
    exact hzt (R.vacant_unique hc _ hx' hy' A B hz' ht')
  have hzm : ¬ φ.Missing z m := by
    intro h
    exact hzt (NearOrbit.isolated_of_two_missing φ h hz hl.symm).symm
  refine ⟨?_,hl⟩
  by_contra hne
  obtain ⟨_,_,r,hr,hmr,hrl⟩ :=
    R.vacant_present_link hc φ hpx hpy A hz hzm hne
  exact hn ⟨hmg,.inl ⟨htm,ht⟩,r,hr,hmr,hl.trans hrl⟩

/-- Complete D.3 for D=7. No choice of a different root table is used
to add link capacities; the exceptional branch is counted in one
genuine table and the sole exception is a physical endpoint. -/
theorem capacity (hc : SevenCritical G) (T : Finset V)
    (hT : ∀ z ∈ T, Nonempty (LockedRemote G x y s z)) :
    (∑ z ∈ T, (7 - G.degree z)) ≤ G.degree s - 1 := by
  classical
  let A (z : V) (hz : z ∈ T) := Classical.choice (hT z hz)
  have hsT : s ∉ T := fun h => (A s h).zs rfl
  have hcap := hc.max_degree_le s
  by_cases hex : ∃ (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7),
      ¬ φ.Missing x γ ∧ ¬ φ.Missing y γ ∧ ∃ z ∈ T, φ.Missing z γ
  · obtain ⟨φ,γ,hpx,hpy,z,hzT,hzg⟩ := hex
    let a := A z hzT
    have hz4 := R.vacant_slots_four hc φ hpx hpy a hzg
    have htip := R.tip_card_le hc φ hpx hpy
    have hsz := a.zs.symm
    have hszsum := rootSlots_sum_le hc φ hpx hpy ({s,z}:Finset V) (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨R.sx,R.sy⟩
      · exact ⟨a.zx,a.zy⟩)
    simp [hsz] at hszsum
    have hs5 : 5 ≤ G.degree s := by omega
    have hU (v : V) (hv : v ∈ T) : G.degree v = 5 := by
      have hd := (A v hv).dz
      by_contra hn
      have hv4 : G.degree v ≤ 4 := by omega
      have hvγ := R.low_present hc φ hpx hpy (A v hv) hv4
      have hzv : z ≠ v := fun h => hvγ (h ▸ hzg)
      have hv3 : 3 ≤ (rootSlots φ γ v).card := by
        have hm := remote_missing_card R.root (A v hv).zx (A v hv).zy φ
        have hsub : φ.retainedMissing univ v ⊆ rootSlots φ γ v := by
          intro m hm
          exact (mem_rootSlots φ γ v m).2 (R.low_missing_link hc φ hpx hpy
            (A v hv) hv4 (mem_filter.mp hm).2)
        have h := card_le_card hsub
        omega
      have h := rootSlots_sum_le hc φ hpx hpy ({z,v}:Finset V) (by
        intro u hu
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨a.zx,a.zy⟩
        · exact ⟨(A _ hv).zx,(A _ hv).zy⟩)
      simp [hzv] at h
      omega
    let U := T.erase z
    let Extra := U.filter (fun t => ∃ m, φ.Missing t m ∧ ¬ RootSlot φ γ t m)
    have present (t : V) (ht : t ∈ U) : ¬ φ.Missing t γ := by
      intro h
      exact (mem_erase.mp ht).1 (R.vacant_unique hc φ hpx hpy
        (A t (mem_erase.mp ht).2) a h hzg)
    have exLink (t : V) (ht : t ∈ U) (m : Fin 7)
        (hm : φ.Missing t m) (hn : ¬ RootSlot φ γ t m) :
        m = φ.colour a.leg ∧ (φ.twoColour m γ).Reachable t z :=
      R.exception_link hc φ hpx hpy a (A t (mem_erase.mp ht).2)
        (mem_erase.mp ht).1.symm hzg (present t ht) hm hn
    have hExtra : Extra.card ≤ 1 := by
      apply card_le_one.mpr
      intro t ht v hv
      by_contra htv
      obtain ⟨htU,m,hm,hn⟩ := mem_filter.mp ht
      obtain ⟨hvU,n,hvn,hvn'⟩ := mem_filter.mp hv
      obtain ⟨hmc,hl⟩ := exLink t htU m hm hn
      obtain ⟨hnc,hvl⟩ := exLink v hvU n hvn hvn'
      have heq : n = m := hnc.trans hmc.symm
      have hvM : φ.Missing v m := heq ▸ hvn
      have hvL : (φ.twoColour m γ).Reachable v z := heq ▸ hvl
      have hzm : ¬ φ.Missing z m := fun h => h a.leg hmc.symm
      exact φ.three_kempe_ends_separate (mem_erase.mp htU).1.symm
        (mem_erase.mp hvU).1.symm htv
        (endpoint_of_present_missing φ hzm hzg)
        (endpoint_of_missing_present φ hm (present t htU))
        (endpoint_of_missing_present φ hvM (present v hvU))
        hl.symm hvL.symm
    have hper (t : V) (ht : t ∈ U) :
        2 ≤ (rootSlots φ γ t).card + (if t ∈ Extra then 1 else 0) := by
      have htT := (mem_erase.mp ht).2
      have hm := remote_missing_card R.root (A t htT).zx (A t htT).zy φ
      rw [hU t htT] at hm
      by_cases he : t ∈ Extra
      · have hsub : φ.retainedMissing univ t ⊆ insert (φ.colour a.leg) (rootSlots φ γ t) := by
          intro m h
          have htm := (mem_filter.mp h).2
          by_cases hn : RootSlot φ γ t m
          · exact mem_insert_of_mem ((mem_rootSlots φ γ t m).2 hn)
          · exact mem_insert.mpr (.inl (exLink t ht m htm hn).1)
        have hh := (card_le_card hsub).trans (card_insert_le _ _)
        simp only [if_pos he]
        omega
      · have hsub : φ.retainedMissing univ t ⊆ rootSlots φ γ t := by
          intro m h
          apply (mem_rootSlots φ γ t m).2
          by_contra hn
          exact he (mem_filter.mpr ⟨ht,m,(mem_filter.mp h).2,hn⟩)
        have h := card_le_card hsub
        simp only [if_neg he,Nat.add_zero]
        omega
    have hh := sum_le_sum (s := U) hper
    rw [sum_add_distrib,← sum_filter] at hh
    change (∑ _ ∈ U, (2:ℕ)) ≤ (∑ t ∈ U, (rootSlots φ γ t).card) +
      ∑ _ ∈ U.filter (fun t => t ∈ Extra), (1:ℕ) at hh
    have heq : U.filter (fun t => t ∈ Extra) = Extra := by
      ext t
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [heq] at hh
    have hcount : 2 * U.card ≤ (∑ t ∈ U, (rootSlots φ γ t).card) + Extra.card := by
      simpa [Nat.mul_comm] using hh
    have hTsum := rootSlots_sum_le hc φ hpx hpy T (fun v hv => ⟨(A v hv).zx,(A v hv).zy⟩)
    have hsplit := sum_erase_add T (fun v => (rootSlots φ γ v).card) hzT
    change (∑ v ∈ U, (rootSlots φ γ v).card) + (rootSlots φ γ z).card = _ at hsplit
    have hcard : U.card ≤ 1 := by omega
    have hcardT := card_erase_add_one hzT
    change U.card + 1 = T.card at hcardT
    have hsum : (∑ v ∈ T, (7 - G.degree v)) = 2*T.card := by
      calc
        _ = ∑ _ ∈ T, (2:ℕ) := by
          apply sum_congr rfl
          intro v hv
          rw [hU v hv]
        _ = _ := by simp [mul_comm]
    omega
  · obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.root
    obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc R.root R.dx R.dy φ
    have hper (z : V) (hz : z ∈ T) : 7-G.degree z ≤ (rootSlots φ γ z).card := by
      rw [← remote_missing_card R.root (A z hz).zx (A z hz).zy φ]
      apply card_le_card
      intro m hm
      have hzg : ¬ φ.Missing z γ := fun h => hex ⟨φ,γ,hpx,hpy,z,hz,h⟩
      apply (mem_rootSlots φ γ z m).2
      by_contra hn
      obtain ⟨hx',hy',hz'⟩ := R.create_vacancy hc φ hpx hpy hzg (mem_filter.mp hm).2 hn
      exact hex ⟨_,γ,hx',hy',z,hz,hz'⟩
    have hsum := sum_le_sum (s := T) hper
    have hslots := rootSlots_sum_le hc φ hpx hpy (insert s T) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨R.sx,R.sy⟩
      · exact ⟨(A v hv).zx,(A v hv).zy⟩)
    rw [sum_insert hsT] at hslots
    have htip := R.tip_card_le hc φ hpx hpy
    omega

end LockedRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.rootSlots_sum_le
#print axioms Main7A2.AuditSpecial.LockedRoot.tip_card_le
#print axioms Main7A2.AuditSpecial.LockedRoot.vacant_unique
#print axioms Main7A2.AuditSpecial.LockedRoot.exception_link
#print axioms Main7A2.AuditSpecial.LockedRoot.capacity
