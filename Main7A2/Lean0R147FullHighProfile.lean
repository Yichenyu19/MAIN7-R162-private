import Main7A2.Lean0R146FullHighIncidence
import Main7A2.AuditR99SigmaReceiverClosed

open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean0R147
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem singleton_five_set {x : V} (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x) : FiveVertices G = {x} := by
  ext v
  simp only [FiveVertices,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨hfive v,fun h => h ▸ hx⟩

theorem singleton_private_set {x : V} (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x) :
    PNeighbours G x = ActualFiveReceivers G := by
  classical
  apply eq_of_subset_of_card_le (filter_subset _ _)
  apply card_le_card
  intro q hq
  obtain ⟨_,_,a,da,he⟩ := mem_filter.mp hq
  have ha : a ∈ lowHits G q := by rw [he]; simp
  have e := ((mem_lowHits G q a).1 ha).1
  exact mem_filter.mpr ⟨hq,(hfive a da) ▸ e.symm⟩

/-- The singleton's full supports are exactly the private and mixed rows. -/
theorem singleton_support_partition (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x : V} (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x) :
    (fullNeighbours G x).card = (ActualFiveReceivers G).card + (MixedOwned G).card := by
  classical
  let P := ActualFiveReceivers G
  let B := MixedOwned G
  let F := fullNeighbours G x
  have hFive := singleton_five_set hx hfive
  have hP : P ⊆ F := by
    intro q hq
    obtain ⟨_,dq,a,da,he⟩ := mem_filter.mp hq
    have ha : a ∈ lowHits G q := by rw [he]; simp
    have e := ((mem_lowHits G q a).1 ha).1
    exact (mem_fullNeighbours G x q).2 ⟨(hfive a da) ▸ e.symm,dq⟩
  have hB : B ⊆ F := by
    intro q hq
    obtain ⟨hq7,hf,hl⟩ := mem_filter.mp hq
    have h := (r97_mixed_exact hc hS hq).2.1
    rw [r35c_neighboursIn_card,hFive] at h
    have e : G.Adj q x := by
      by_contra hn
      have hz : ({x}:Finset V).filter (G.Adj q) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,ev⟩ := mem_filter.mp hv
        exact hn ((mem_singleton.mp hv) ▸ ev)
      rw [hz] at h
      simp at h
    exact (mem_fullNeighbours G x q).2 ⟨e.symm,(mem_degreeClass G q 7).1 hq7⟩
  have hdis : Disjoint P B := by
    apply disjoint_left.mpr
    intro q hqP hqB
    obtain ⟨_,_,a,_,he⟩ := mem_filter.mp hqP
    have h := (r97_mixed_exact hc hS hqB).1
    rw [he,card_singleton] at h
    omega
  have hU : P ∪ B = F := by
    apply Subset.antisymm (union_subset hP hB)
    intro q hq
    obtain ⟨e,dq⟩ := (mem_fullNeighbours G x q).1 hq
    have h5 : neighboursIn G (FiveVertices G) q = 1 := by
      rw [r35c_neighboursIn_card,hFive]
      have hz : ({x}:Finset V).filter (G.Adj q) = {x} := by
        ext v
        simp only [mem_filter,mem_singleton]
        exact ⟨And.left,fun h => ⟨h,h.symm ▸ e.symm⟩⟩
      rw [hz,card_singleton]
      norm_num
    have hsplit := lowHits_split (G := G) q
    have hLnon : 0 ≤ neighboursIn G (Low G) q := by rw [r35c_neighboursIn_card]; positivity
    by_cases hL : neighboursIn G (Low G) q = 0
    · have hcard : (lowHits G q).card = 1 := by omega
      have hm : x ∈ lowHits G q := (mem_lowHits G q x).2 ⟨e.symm,by omega⟩
      have he : lowHits G q = {x} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [hcard,card_singleton])).symm
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,dq,x,hx,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_degreeClass G q 7).2 dq,by omega,by omega⟩)
  change F.card = P.card+B.card
  rw [← hU,card_union_of_disjoint hdis]

theorem singleton_full_high_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (x : V) (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q = 7) :
    let k := (degreeClass G 4).card
    let P := (ActualFiveReceivers G).card
    let N := (PrivateQuarticSupports G).card
    let b := (MixedOwned G).card
    let t := (DoubleFull G).card
    ActualClean G = ∅ ∧ (∀ v, 4 ≤ G.degree v) ∧
    P ≤ 1 ∧ N + P = 1 ∧ b + P = 5 ∧ 1 ≤ k ∧ k+P ≤ 3 ∧
    4*k = N+b+2*t := by
  classical
  dsimp only
  let k := (degreeClass G 4).card
  let P := (ActualFiveReceivers G).card
  let N := (PrivateQuarticSupports G).card
  let b := (MixedOwned G).card
  let t := (DoubleFull G).card
  let z := (ActualClean G).card
  have hA := singleton_five_set hx hfive
  have hAs : (FiveVertices G).card ≤ 2 := by simp [hA]
  have hpriv := singleton_private_set hx hfive
  have hF : (fullNeighbours G x).card = 5 := by
    have he : fullNeighbours G x = G.neighborFinset x := by
      ext q
      rw [mem_fullNeighbours,SimpleGraph.mem_neighborFinset]
      exact ⟨And.left,fun e => ⟨e,hxfull q e⟩⟩
    rw [he,SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hcharge := r98_small_five_charge hc hS hAs hx
  rw [hF,hpriv] at hcharge
  change clmzCharge G x = -1+5/2+(P:ℚ)/2 at hcharge
  have hbudget := r97_exact_ordinary_budget hc hS
  rw [hA,sum_singleton] at hbudget
  change clmzCharge G x+(z:ℚ)+(N:ℚ)/2=2 at hbudget
  have hpay : (P:ℚ)+2*(z:ℚ)+(N:ℚ)=1 := by linarith
  have hpayN : P+2*z+N=1 := by exact_mod_cast hpay
  have hz : z=0 := by omega
  have hZ : ActualClean G = ∅ := card_eq_zero.mp hz
  have hP : P≤1 := by omega
  have hPN : N+P=1 := by omega
  have hR : (R66Receivers G).card ≤ 1 := by
    unfold R66Receivers
    rw [hZ,empty_union]
    have hu := card_union_le (ActualFiveReceivers G) (PrivateQuarticSupports G)
    change _ ≤ P+N at hu
    omega
  have h3 := r99_no_cubic_small_receivers hc hS hR
  have hmin (v : V) : 4 ≤ G.degree v := by
    have hl := r68_ordinary_min_degree hc hS v
    by_contra hn
    have hv : v ∈ degreeClass G 3 := (mem_degreeClass G v 3).2 (by omega)
    have hpos := card_pos.mpr ⟨v,hv⟩
    omega
  have hpart := singleton_support_partition hc hS hx hfive
  rw [hF] at hpart
  change 5=P+b at hpart
  have hinc := r97_quartic_incidence hc hS
  change 4*(k:ℤ)=(N:ℤ)+(b:ℤ)+2*(t:ℤ) at hinc
  have ht := r97_double_quartic_count hc hS
  change t≤k at ht
  exact ⟨hZ,hmin,hP,hPN,by omega,by omega,by omega,by omega⟩

theorem singleton_full_high_k_ne_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (x : V) (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q = 7) :
    (degreeClass G 4).card ≠ 1 := by
  classical
  obtain ⟨hZ,hmin,hP,hPN,hb,hk,hkp,hi⟩ := singleton_full_high_profile hc hS x hx hfive hxfull
  let k := (degreeClass G 4).card
  let w := (degreeClass G 6).card
  let P := (ActualFiveReceivers G).card
  let N := (PrivateQuarticSupports G).card
  let b := (MixedOwned G).card
  let t := (DoubleFull G).card
  intro hk1
  change k=1 at hk1
  change N+P=1 at hPN
  change b+P=5 at hb
  change 4*k=N+b+2*t at hi
  change P≤1 at hP
  have hp1 : P=1 := by omega
  have hlo := Main7A2.Lean0R146.six_incidence_lower hc hS hmin
    (fun a ha q e => hxfull q (hfive a ha ▸ e))
  have hup := Main7A2.Lean0R146.full_high_incidence_upper hc hS hmin x hx hfive hxfull hZ
  change 2*(w:ℤ) ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) ∧
    (w:ℤ)*(7-(w:ℤ)) ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) at hlo
  change edgesBetween G (degreeClass G 6) (degreeClass G 7) ≤ 2*(k:ℤ)+4+(P:ℤ) at hup
  have hw3 : w≤3 := by omega
  have hw1 : w≤1 := by
    interval_cases w <;> norm_num at * <;> omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<P by omega)
  obtain ⟨_,dq,a,da,he⟩ := mem_filter.mp hq
  have hl : (lowHits G q).card=1 := by rw [he,card_singleton]
  have hpart := four_class_degree hc q
  have hsplit := lowHits_split (G := G) q
  rw [dq] at hpart
  have h6 : neighboursIn G (degreeClass G 6) q ≤ (w:ℤ) := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast card_filter_le (degreeClass G 6) (G.Adj q)
  have hqQ := (mem_degreeClass G q 7).2 dq
  have hsub : (degreeClass G 7).filter (G.Adj q) ⊆ (degreeClass G 7).erase q := by
    intro u hu
    obtain ⟨hu,e⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨e.ne.symm,hu⟩
  have hcap := card_le_card hsub
  rw [card_erase_of_mem hqQ] at hcap
  have h3 : (degreeClass G 3).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have := (mem_degreeClass G v 3).1 hv
    have := hmin v
    omega
  have hF := singleton_five_set hx hfive
  have hQ := r51c_full_degree_count G hc hS
  rw [h3,hF,card_singleton] at hQ
  change (degreeClass G 7).card=3*0+2*k+1+2 at hQ
  rw [r35c_neighboursIn_card G (degreeClass G 7)] at hpart
  omega

end Main7A2.Lean0R147
#print axioms Main7A2.Lean0R147.singleton_five_set
#print axioms Main7A2.Lean0R147.singleton_private_set
#print axioms Main7A2.Lean0R147.singleton_support_partition
#print axioms Main7A2.Lean0R147.singleton_full_high_profile
#print axioms Main7A2.Lean0R147.singleton_full_high_k_ne_one
