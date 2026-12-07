import Main7A2.AuditR93SharedMarkActual
import Main7A2.AuditR99SigmaReceiverClosed
import Main7A2.AuditR97DoubleQuarticBound

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The existing R93 shared-mark budget is stronger than the
cycle argument at the four-owner zero-slack boundary. -/
theorem four_owner_zero_slack_mark_unique (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 4)
    (hL : Budget G = 0) (hZ : ActualClean G = ∅)
    (hP : (ActualFiveReceivers G).card ≤ 1)
    {s : V} (hs : s ∈ MarkedSix G) :
    neighboursIn G (FiveVertices G) s = 1 := by
  classical
  have hd := (mem_degreeClass G s 6).1 (mem_filter.mp hs).1
  obtain ⟨_,x,dx,esx⟩ := mem_filter.mp hs
  have hpos : 0 < neighboursIn G (FiveVertices G) s := by
    rw [r35c_neighboursIn_card]
    have hh := card_pos.mpr (show ((FiveVertices G).filter (G.Adj s)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dx⟩,esx⟩⟩)
    omega
  have hcap := r96_ordinary_three_marked_closed hc hS hd
  by_contra hn
  have htwo : neighboursIn G (FiveVertices G) s = 2 := by omega
  let O := (FiveVertices G).filter (G.Adj s)
  have hO : O.card = 2 := by
    rw [r35c_neighboursIn_card] at htwo
    change ((O.card:ℤ)) = 2 at htwo
    exact_mod_cast htwo
  obtain ⟨u,v,huv,hset⟩ := card_eq_two.mp hO
  have hu : u ∈ O := by rw [hset]; simp
  have hv : v ∈ O := by rw [hset]; simp
  have du := (mem_filter.mp (mem_filter.mp hu).1).2
  have dv := (mem_filter.mp (mem_filter.mp hv).1).2
  have eu := (mem_filter.mp hu).2
  have ev := (mem_filter.mp hv).2
  have hglobal := global_slack hc
  have hlow := marked_low_zero hc hS
  have hD : 0 ≤ edgesBetween G (MarkedSix G) (DoubleFull G) := by
    unfold edgesBetween
    exact sum_nonneg (fun w _ => by rw [r35c_neighboursIn_card]; positivity)
  have hSsum : 0 ≤ ∑ w ∈ MarkedSix G, Slack G w :=
    sum_nonneg (fun w hw => slack_nonneg hc hw)
  rw [hL,hlow] at hglobal
  have hsum0 : (∑ w ∈ MarkedSix G, Slack G w) = 0 := by omega
  have hrest : 0 ≤ ∑ w ∈ (MarkedSix G).erase s, Slack G w :=
    sum_nonneg (fun w hw => slack_nonneg hc (mem_erase.mp hw).2)
  have he := sum_erase_add (f := Slack G) (a:=s) (MarkedSix G) hs
  have hslack : Slack G s = 0 := by
    have hh := slack_nonneg hc hs
    omega
  have hbudget := shared_mark_actual_budget hc hS hd du dv huv eu ev htwo
  have hclean : neighboursIn G (ActualClean G) s = 0 := by
    rw [r35c_neighboursIn_card,hZ]
    simp
  have hp : neighboursIn G (ActualFiveReceivers G) s ≤ 1 := by
    rw [r35c_neighboursIn_card]
    have hh := card_filter_le (ActualFiveReceivers G) (G.Adj s)
    omega
  have hdouble : 0 ≤ neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have hmax : (0:ℤ) ≤ max ((CrossTargets G s u).card:ℤ) ((CrossTargets G s v).card:ℤ) :=
    (by positivity : (0:ℤ) ≤ ((CrossTargets G s u).card:ℤ)).trans (le_max_left _ _)
  rw [hA,hslack,hclean] at hbudget
  norm_num at hbudget
  omega

theorem four_owner_zero_slack_six_incidence_le_two (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 4)
    (hL : Budget G = 0) (hZ : ActualClean G = ∅)
    (hN : PrivateQuarticSupports G = ∅)
    (hP : (ActualFiveReceivers G).card ≤ 1) (hb : (MixedOwned G).card = 4) :
    edgesBetween G (FiveVertices G) (degreeClass G 6) ≤ 2 := by
  classical
  have hrow (s : V) (hs : s ∈ MarkedSix G) :
      neighboursIn G (FiveVertices G) s = 1 :=
    four_owner_zero_slack_mark_unique hc hS hA hL hZ hP hs
  have hJ : edgesBetween G (FiveVertices G) (degreeClass G 6) =
      ((MarkedSix G).card:ℤ) := by
    rw [edgesBetween_comm G (FiveVertices G) (degreeClass G 6),← marks_cover_five_edges]
    unfold edgesBetween
    rw [sum_congr rfl hrow]
    simp
  have hg := r99_no_cubic_single_private_five hc hS hZ hN hP
  have hh := marked_three_general hc hS
  rw [hJ,hL,hb,hN,card_empty,hg] at hh
  omega

/-- With no saturated support, four mixed supports and total
charge two require at least four five--six incidences. This
uses aggregate physical pure-support counts, not owner cases. -/
theorem four_owner_no_q4_six_incidence_ge_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 4)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hσ : (∑ y ∈ FiveVertices G, clmzCharge G y) = 2)
    (hb : (MixedOwned G).card = 4)
    (hQ4 : ∀ w ∈ PureOwned G, neighboursIn G (FiveVertices G) w ≤ 3) :
    4 ≤ edgesBetween G (FiveVertices G) (degreeClass G 6) := by
  classical
  have hn45 (x y : V) (dx : G.degree x = 5) (dy : G.degree y = 4) :
      ¬ G.Adj x y := fun e => r44c_no_tight45 G hc hS dy dx e.symm
  have hcI := five_credit_identity hc hS hn45
  rw [credit_partition,hσ,hA] at hcI
  have hm (w : V) (hw : w ∈ MixedOwned G) : FiveCredit G w = 1/2 := by
    have hh := r97_mixed_exact hc hS hw
    unfold FiveCredit
    rw [hh.1,hh.2.1]
    norm_num
  rw [sum_congr rfl hm,sum_const,nsmul_eq_mul,hb] at hcI
  norm_num at hcI
  have hpc : (PureOwned G).card = 4 := by
    have hh : ((PureOwned G).card:ℚ) = 4 := by linarith
    exact_mod_cast hh
  have hpi : edgesBetween G (PureOwned G) (FiveVertices G) ≤ 12 := by
    unfold edgesBetween
    have hh := sum_le_sum (s:=PureOwned G) hQ4
    rw [sum_const,nsmul_eq_mul,hpc] at hh
    norm_num at hh
    exact hh
  have hmi : edgesBetween G (MixedOwned G) (FiveVertices G) = 4 := by
    unfold edgesBetween
    rw [sum_congr rfl (fun w hw => (r97_mixed_exact hc hS hw).2.1),
      sum_const,nsmul_eq_mul,hb]
    norm_num
  have he : edgesBetween G (FiveVertices G) (FiveVertices G) = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have hh : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hind v hv w (mem_filter.mp hw).1 (mem_filter.mp hw).2
    simp [hh]
  have hj := five_degree_identity hc hS hn45
  rw [he,hA,edgesBetween_comm G (FiveVertices G) (degreeClass G 7),
    incidence_partition,hmi] at hj
  omega

/-- Short actual-graph endpoint for the no-saturated, at-most-one
private case. All aggregate arithmetic is discharged internally. -/
theorem four_owner_zero_slack_no_q4_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 4)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hσ : (∑ y ∈ FiveVertices G, clmzCharge G y) = 2)
    (hL : Budget G = 0) (hZ : ActualClean G = ∅)
    (hN : PrivateQuarticSupports G = ∅)
    (hP : (ActualFiveReceivers G).card ≤ 1) (hb : (MixedOwned G).card = 4)
    (hQ4 : ∀ w ∈ PureOwned G, neighboursIn G (FiveVertices G) w ≤ 3) : False := by
  have hlo := four_owner_no_q4_six_incidence_ge_four hc hS hA hind hσ hb hQ4
  have hhi := four_owner_zero_slack_six_incidence_le_two hc hS hA hL hZ hN hP hb
  omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.four_owner_zero_slack_mark_unique
#print axioms Main7A2.Lean1R143.four_owner_zero_slack_no_q4_impossible
