import Main7A2.R51CExactOrdinaryProfile
import Main7A2.AuditR92MarkedSingleLow

open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean0R146
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem six_incidence_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 4 ≤ G.degree v)
    (hall : ∀ a, G.degree a = 5 → ∀ q, G.Adj a q → G.degree q = 7) :
    2*((degreeClass G 6).card:ℤ) ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) ∧
    ((degreeClass G 6).card:ℤ)*(7-((degreeClass G 6).card:ℤ)) ≤
      edgesBetween G (degreeClass G 6) (degreeClass G 7) := by
  classical
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have htwo (v : V) (hv : v ∈ W) : 2 ≤ neighboursIn G Q v := by
    have hd := (mem_degreeClass G v 6).1 hv
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hd]; omega)
    exact full_count_two G hc ((G.mem_neighborFinset v b).1 hb)
  have hcross (v : V) (hv : v ∈ W) : 7-(W.card:ℤ) ≤ neighboursIn G Q v := by
    have hd := (mem_degreeClass G v 6).1 hv
    have hL : (Low G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      have h4 := (mem_filter.mp ha).2
      have h4' : G.degree a = 4 := by have := hmin a; omega
      have hh := r51c_quartic_all_full G hc hS h4' v e.symm
      omega
    have hA : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      have hh := hall a (mem_filter.mp ha).2 v e.symm
      omega
    have hsub : W.filter (G.Adj v) ⊆ W.erase v := by
      intro a ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨e.ne.symm,ha⟩
    have hcap := card_le_card hsub
    rw [card_erase_of_mem hv] at hcap
    have hwpos := card_pos.mpr ⟨v,hv⟩
    have hpart := four_class_degree hc v
    rw [r35c_neighboursIn_card G (Low G),r35c_neighboursIn_card G (FiveVertices G),hL,hA,hd] at hpart
    change 0+0+neighboursIn G W v+neighboursIn G Q v=6 at hpart
    rw [r35c_neighboursIn_card G W] at hpart
    omega
  have h1 := sum_le_sum (s := W) htwo
  have h2 := sum_le_sum (s := W) hcross
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  change (W.card:ℤ)*2 ≤ edgesBetween G W Q at h1
  change (W.card:ℤ)*(7-(W.card:ℤ)) ≤ edgesBetween G W Q at h2
  exact ⟨by simpa [mul_comm] using h1,h2⟩

theorem full_high_incidence_upper (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 4 ≤ G.degree v)
    (x : V) (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q = 7)
    (hZ : ActualClean G = ∅) :
    edgesBetween G (degreeClass G 6) (degreeClass G 7) ≤
      2*((degreeClass G 4).card:ℤ)+4+((ActualFiveReceivers G).card:ℤ) := by
  classical
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let P := ActualFiveReceivers G
  have hLow : Low G = degreeClass G 4 := by
    ext v
    simp only [Low,mem_filter,mem_univ,true_and,mem_degreeClass]
    have := hmin v
    omega
  have hFive : FiveVertices G = {x} := by
    ext v
    simp only [FiveVertices,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨hfive v,fun h => h ▸ hx⟩
  have hrow (q : V) (hq : q ∈ Q) :
      neighboursIn G W q + neighboursIn G (Low G) q + neighboursIn G (FiveVertices G) q ≤
        3 + (if q ∈ P then (1:ℤ) else 0) := by
    have dq := (mem_degreeClass G q 7).1 hq
    have hs := lowHits_split (G := G) q
    change neighboursIn G (degreeClass G 6) q + neighboursIn G (Low G) q + neighboursIn G (FiveVertices G) q ≤ _
    have cap (a : V) (e : G.Adj q a) (ha : G.degree a ≤ 5) :
        neighboursIn G (degreeClass G 6) q + (lowHits G q).card ≤ (G.degree a:ℤ)-1 := by
      have hf := full_count_val G hc e
      have h := four_class_degree hc q
      rw [dq] at h
      omega
    by_cases h4 : ∃ a, G.degree a = 4 ∧ G.Adj q a
    · obtain ⟨a,da,e⟩ := h4
      have hc' := cap a e (show G.degree a ≤ 5 by omega)
      rw [da] at hc'
      split_ifs <;> omega
    · have hnon : (lowHits G q).Nonempty := by
        by_contra hn
        have he := not_nonempty_iff_eq_empty.mp hn
        have hz : q ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,dq,by simp [he]⟩
        rw [hZ] at hz
        exact notMem_empty q hz
      obtain ⟨a,ha⟩ := hnon
      have ⟨ea,da⟩ := (mem_lowHits G q a).1 ha
      have da5 : G.degree a = 5 := by
        have := hmin a
        by_contra hn
        exact h4 ⟨a,by omega,ea⟩
      have he : lowHits G q = {a} := by
        ext b
        constructor
        · intro hb
          obtain ⟨eb,db⟩ := (mem_lowHits G q b).1 hb
          have db5 : G.degree b = 5 := by
            have := hmin b
            by_contra hn
            exact h4 ⟨b,by omega,eb⟩
          exact mem_singleton.mpr ((hfive b db5).trans (hfive a da5).symm)
        · intro hb
          rwa [mem_singleton.mp hb]
      have hP : q ∈ P := mem_filter.mpr ⟨mem_univ _,dq,a,da5,he⟩
      have hc' := cap a ea da
      rw [da5] at hc'
      rw [if_pos hP]
      omega
  have hPsub : P ⊆ Q := fun q hq => (mem_degreeClass G q 7).2 (mem_filter.mp hq).2.1
  have hPQ : Q.filter (fun q => q ∈ P) = P := by
    ext q
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hPsub h,h⟩⟩
  have hsum := sum_le_sum (s := Q) hrow
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,hPQ] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  change edgesBetween G Q W + edgesBetween G Q (Low G) + edgesBetween G Q (FiveVertices G) ≤ (Q.card:ℤ)*3+(P.card:ℤ) at hsum
  rw [edgesBetween_comm G Q W,edgesBetween_comm G Q (Low G),edgesBetween_comm G Q (FiveVertices G)] at hsum
  have hrow4 (a : V) (ha : a ∈ Low G) : neighboursIn G Q a = 4 := by
    rw [hLow] at ha
    have da := (mem_degreeClass G a 4).1 ha
    have he : Q.filter (G.Adj a) = G.neighborFinset a := by
      ext q
      simp only [mem_filter,SimpleGraph.mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨(mem_degreeClass G q 7).2 (r51c_quartic_all_full G hc hS da q e),e⟩⟩
    rw [r35c_neighboursIn_card,he,SimpleGraph.card_neighborFinset_eq_degree,da]
    norm_num
  have hL : edgesBetween G (Low G) Q = 4*((degreeClass G 4).card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hrow4,sum_const,nsmul_eq_mul,hLow]
    ring
  have hA : edgesBetween G (FiveVertices G) Q = 5 := by
    unfold edgesBetween
    rw [hFive,sum_singleton,r35c_neighboursIn_card]
    have he : Q.filter (G.Adj x) = G.neighborFinset x := by
      ext q
      simp only [mem_filter,SimpleGraph.mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨(mem_degreeClass G q 7).2 (hxfull q e),e⟩⟩
    rw [he,SimpleGraph.card_neighborFinset_eq_degree,hx]
    norm_num
  have h3 : degreeClass G 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have := (mem_degreeClass G v 3).1 hv
    have := hmin v
    omega
  have hQ := r51c_full_degree_count G hc hS
  rw [h3,hFive,card_empty,card_singleton] at hQ
  change Q.card = 3*0+2*(degreeClass G 4).card+1+2 at hQ
  rw [hL,hA] at hsum
  change edgesBetween G W Q ≤ 2*((degreeClass G 4).card:ℤ)+4+(P.card:ℤ)
  omega

end Main7A2.Lean0R146
#print axioms Main7A2.Lean0R146.six_incidence_lower
#print axioms Main7A2.Lean0R146.full_high_incidence_upper
