import Main7A2.AuditR102ResidualFirstCase
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem second_case_missing (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l) :
    φ.Missing h (φ.colour P.j) :=
  (P.force_six hc φ hj (hg.trans_ne (φ.proper P.l P.j P.hvh.symm)) (.inr rfl)).1

theorem second_case_six_lock (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    {m : Fin 7} (hm : φ.Missing y m) :
    (φ.twoColour m (φ.colour P.j)).Reachable h y := by
  classical
  by_contra hn
  let t := φ.colour P.j
  let ψ := φ.kempeSwap m t h
  have hht := P.second_case_missing hc φ hj hg
  have hR := common_outside_swap_preserve hc P.root.edge φ hj (.inr rfl) hm hn
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m t P.j hn]
    exact hj
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    rw [φ.kempeSwap_colour_of_not_reachable m t P.l hn]
    by_cases hr : (φ.twoColour m t).Reachable h w
    · rw [φ.kempeSwap_colour_of_reachable m t P.g hr,hg,
        Equiv.swap_apply_of_ne_of_ne (hm P.l) (φ.proper P.l P.j P.hvh.symm)]
    · rw [φ.kempeSwap_colour_of_not_reachable m t P.g hr,hg]
  have hht' := P.second_case_missing hc ψ hj' hg'
  have hhm : ψ.Missing h m :=
    (φ.missing_kempeSwap m t m h h SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hht)
  obtain ⟨d,hd⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm ψ
  have hm' : m ∈ ψ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hhm⟩
  have ht' : ψ.colour P.j ∈ ψ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hht'⟩
  rw [hd,mem_singleton] at hm' ht'
  exact (mem_filter.mp hj').2.2 ((hm'.trans ht'.symm) ▸
    ((φ.missing_kempeSwap_of_not_reachable m t m h y hn).2 hm))

/-- If the strong common stem's arm uses a five-root vacancy,
its end cannot miss the common stem colour: the two-edge physical
path would terminate away from the locked six endpoint. -/
theorem second_case_arm_present (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (hk : φ.Missing y (φ.colour P.k)) :
    ¬ φ.Missing u (φ.colour P.j) := by
  intro hu
  have hhu : h ≠ u := by
    intro he
    have hd := P.root.dh
    rw [he] at hd
    have := P.du
    omega
  have hht := P.second_case_missing hc φ hj hg
  have hlink := P.second_case_six_lock hc φ hj hg hk
  have hhm : ¬ φ.Missing h (φ.colour P.k) := by
    intro hh
    obtain ⟨d,hd⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm φ
    have h1 : φ.colour P.k ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hh⟩
    have h2 : φ.colour P.j ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hht⟩
    rw [hd,mem_singleton] at h1 h2
    exact hk P.j (h2.trans h1.symm)
  have hyv : (φ.twoColour (φ.colour P.k) (φ.colour P.j)).Reachable y v :=
    (show (φ.twoColour (φ.colour P.k) (φ.colour P.j)).Adj y v from ⟨P.j,.inr rfl⟩).reachable
  have hvu : (φ.twoColour (φ.colour P.k) (φ.colour P.j)).Reachable v u :=
    (show (φ.twoColour (φ.colour P.k) (φ.colour P.j)).Adj v u from ⟨P.k,.inl rfl⟩).reachable
  exact φ.three_kempe_ends_separate P.root.eh.ne P.huy.symm hhu
    (NearOrbit.endpoint_of_missing_present φ hk (mem_filter.mp hj).2.2)
    (NearOrbit.endpoint_of_present_missing φ hhm hht)
    (NearOrbit.endpoint_of_present_missing φ (fun hh => hh P.k.symm (φ.symmetric P.k.symm)) hu)
    hlink.symm (hyv.trans hvu)

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.second_case_missing
#print axioms Main7A2.AuditSpecial.ResidualArms.second_case_six_lock
#print axioms Main7A2.AuditSpecial.ResidualArms.second_case_arm_present
