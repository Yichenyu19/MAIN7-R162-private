import Main7A2.AuditR96TripleMarkGeometry
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Physical incidence at a triple-mark pure row: internal owners
have no legs and outside owners have at most one. -/
theorem r96_triple_pure_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s) :
    let X := (FiveVertices G).filter (G.Adj s)
    let O := FiveVertices G \ X
    let P := (PureFull G).filter (G.Adj s)
    edgesBetween G P (FiveVertices G) ≤ (O.card:ℤ) := by
  classical
  dsimp only
  let X := (FiveVertices G).filter (G.Adj s)
  let O := FiveVertices G \ X
  let P := (PureFull G).filter (G.Adj s)
  have hsub : X ⊆ FiveVertices G := filter_subset _ _
  have hzero : edgesBetween G X P = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro x hx
    have hx5 := (mem_filter.mp (mem_filter.mp hx).1).2
    have ex := (mem_filter.mp hx).2
    have h := (r96_triple_mark_owner_cap hc hS hs ht hx5).2 ex
    rw [r35c_neighboursIn_card]
    change ((P.filter (G.Adj x)).card:ℤ) = 0
    exact_mod_cast h
  have hrow (x : V) (hx : x ∈ O) : neighboursIn G P x ≤ 1 := by
    have hx5 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have h := (r96_triple_mark_owner_cap hc hS hs ht hx5).1
    rw [r35c_neighboursIn_card]
    exact_mod_cast h
  have hsum := sum_le_sum (s := O) hrow
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  change edgesBetween G O P ≤ (O.card:ℤ) at hsum
  have hsplit := r76_edgesBetween_sdiff_add (G := G) hsub P
  change edgesBetween G O P + edgesBetween G X P = edgesBetween G (FiveVertices G) P at hsplit
  change edgesBetween G P (FiveVertices G) ≤ (O.card:ℤ)
  rw [edgesBetween_comm G]
  omega

theorem r96_triple_mark_no_clean (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s) :
    ActualClean G = ∅ := by
  classical
  let X := (FiveVertices G).filter (G.Adj s)
  let O := FiveVertices G \ X
  let P := (PureFull G).filter (G.Adj s)
  obtain ⟨_,hb,_⟩ := r96_triple_mark_budget hc hS hs ht
  change (∑ x ∈ O, clmzCharge G x) + ((ActualClean G).card:ℚ) ≤ 1 at hb
  obtain ⟨_,hP,_⟩ := r96_triple_mark_row hc hs ht
  change P.card = 3 at hP
  have hI := r96_triple_pure_incidence hc hS hs ht
  change edgesBetween G P (FiveVertices G) ≤ (O.card:ℤ) at hI
  by_contra hn
  have hz : (1:ℚ) ≤ (ActualClean G).card := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
  have hO := sum_le_sum (s := O) (fun v hv => r94_five_quarter hc hS (mem_filter.mp (mem_sdiff.mp hv).1).2)
  simp only [sum_const,nsmul_eq_mul] at hO
  have hOq : (O.card:ℚ) ≤ 0 := by linarith
  have hO0 : O.card = 0 := by
    have hnon : (0:ℚ) ≤ O.card := by positivity
    have h : (O.card:ℚ) = 0 := by linarith
    exact_mod_cast h
  rw [hO0] at hI
  norm_num at hI
  have hPsub : P ⊆ ActualClean G := by
    intro v hv
    have h := single_le_sum (f := neighboursIn G (FiveVertices G))
      (fun u _ => by rw [r35c_neighboursIn_card]; positivity) hv
    change neighboursIn G (FiveVertices G) v ≤ edgesBetween G P (FiveVertices G) at h
    have hvP := (mem_filter.mp hv).1
    rw [pure_owned_partition] at hvP
    rcases mem_union.mp hvP with hc' | ho
    · exact hc'
    · have hpos := (mem_filter.mp ho).2
      omega
  have hcard := card_le_card hPsub
  rw [hP] at hcard
  have hz3 : (3:ℚ) ≤ (ActualClean G).card := by exact_mod_cast hcard
  linarith

/-- All three pure legs are owned; at most four external five-legs
cover them. Consequently at least two are private. -/
theorem r96_triple_mark_private_legs (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s) :
    let X := (FiveVertices G).filter (G.Adj s)
    let O := FiveVertices G \ X
    let P := (PureFull G).filter (G.Adj s)
    3 ≤ O.card ∧ 2 ≤ (P.filter (fun v => neighboursIn G (FiveVertices G) v = 1)).card := by
  classical
  dsimp only
  let X := (FiveVertices G).filter (G.Adj s)
  let O := FiveVertices G \ X
  let P := (PureFull G).filter (G.Adj s)
  let C := P.filter (fun v => neighboursIn G (FiveVertices G) v = 1)
  obtain ⟨_,hP,_⟩ := r96_triple_mark_row hc hs ht
  change P.card = 3 at hP
  have hclean := r96_triple_mark_no_clean hc hS hs ht
  have hO := (r96_triple_mark_budget hc hS hs ht).2.2
  change O.card ≤ 4 at hO
  have hI := r96_triple_pure_incidence hc hS hs ht
  change edgesBetween G P (FiveVertices G) ≤ (O.card:ℤ) at hI
  have hpoint (v : V) (hv : v ∈ P) : 1 ≤ neighboursIn G (FiveVertices G) v := by
    have h := (mem_filter.mp hv).1
    rw [pure_owned_partition,hclean,empty_union] at h
    have hpos := (mem_filter.mp h).2
    omega
  have hsum := sum_le_sum (s := P) hpoint
  simp only [sum_const,nsmul_eq_mul,mul_one,hP] at hsum
  change (3:ℤ) ≤ edgesBetween G P (FiveVertices G) at hsum
  have hrow (v : V) (hv : v ∈ P) :
      (2:ℤ) ≤ neighboursIn G (FiveVertices G) v + (if v ∈ C then 1 else 0) := by
    have h := hpoint v hv
    by_cases he : neighboursIn G (FiveVertices G) v = 1
    · have hm : v ∈ C := mem_filter.mpr ⟨hv,he⟩
      simp [hm,he]
    · have hm : v ∉ C := fun h => he (mem_filter.mp h).2
      simp [hm]
      omega
  have h := sum_le_sum (s := P) hrow
  rw [sum_add_distrib,← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul,mul_one,hP] at h
  have hPC : P.filter (fun v => v ∈ C) = C := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_filter.mp hv).1,hv⟩⟩
  rw [hPC] at h
  change (3:ℤ)*2 ≤ edgesBetween G P (FiveVertices G) + (C.card:ℤ) at h
  change 3 ≤ O.card ∧ 2 ≤ C.card
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_pure_incidence
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_mark_no_clean
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_mark_private_legs
