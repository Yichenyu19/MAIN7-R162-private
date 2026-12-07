import Main7A2.AuditR92MarkedSingleLow
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def CommonLoad (s y : V) : ℤ :=
  (((PureFull G).filter (G.Adj s)).filter (G.Adj y)).card

def PureOne (s : V) : Finset V :=
  ((PureFull G).filter (G.Adj s)).filter
    (fun v => neighboursIn G (FiveVertices G) v = 1)

def PureZero (s : V) : Finset V :=
  ((PureFull G).filter (G.Adj s)).filter
    (fun v => neighboursIn G (FiveVertices G) v = 0)

variable {G}

theorem common_load_sum (s : V) :
    (∑ y ∈ FiveVertices G, CommonLoad G s y) =
      ∑ v ∈ (PureFull G).filter (G.Adj s), neighboursIn G (FiveVertices G) v := by
  classical
  unfold CommonLoad
  simp_rw [← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [r35c_neighboursIn_card]
  simp_rw [show ∀ y, G.Adj y v ↔ G.Adj v y from fun y => ⟨fun h => h.symm,fun h => h.symm⟩]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp

theorem common_load_lower (s : V) :
    2*neighboursIn G (PureFull G) s - ((PureOne G s).card:ℤ) -
      2*((PureZero G s).card:ℤ) ≤ ∑ y ∈ FiveVertices G, CommonLoad G s y := by
  classical
  let Q := (PureFull G).filter (G.Adj s)
  have hr (v : V) (_ : v ∈ Q) :
      (2:ℤ) - (if neighboursIn G (FiveVertices G) v = 1 then 1 else 0) -
        (if neighboursIn G (FiveVertices G) v = 0 then 2 else 0) ≤
          neighboursIn G (FiveVertices G) v := by
    have h : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
    split_ifs <;> omega
  have h := sum_le_sum (s := Q) hr
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [common_load_sum,r35c_neighboursIn_card]
  change 2*(Q.card:ℤ) - ((PureOne G s).card:ℤ) -
    2*((PureZero G s).card:ℤ) ≤ ∑ v ∈ Q, neighboursIn G (FiveVertices G) v
  change (Q.card:ℤ)*2 - ((PureOne G s).card:ℤ) -
    (PureZero G s).card*2 ≤ _ at h
  omega

/-- The shared-mark upper bound counts physical common neighbours.
Choose the larger of the two cross-target counts as the first root. -/
theorem shared_load_upper (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hy : G.degree y = 5) (hxy : x ≠ y) (ex : G.Adj s x) (ey : G.Adj s y) :
    (∑ v ∈ FiveVertices G, CommonLoad G s v) ≤
      ((FiveVertices G).card:ℤ)*Slack G s +
      (((FiveVertices G).card:ℤ)-2)*(1-((CrossTargets G s x).card:ℤ)) -
      ((CrossTargets G s x).card:ℤ) - ((CrossTargets G s y).card:ℤ) := by
  classical
  let A := FiveVertices G
  let O := (A.erase x).erase y
  let Kx : ℤ := (CrossTargets G s x).card
  let Ky : ℤ := (CrossTargets G s y).card
  have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hyA : y ∈ A := mem_filter.mpr ⟨mem_univ _,hy⟩
  have hyE : y ∈ A.erase x := mem_erase.mpr ⟨hxy.symm,hyA⟩
  have hcard : O.card + 2 = A.card := by
    dsimp [O]
    rw [card_erase_of_mem hyE,card_erase_of_mem hxA]
    have h := card_pos.mpr ⟨y,hyE⟩
    rw [card_erase_of_mem hxA] at h
    omega
  have hcardZ : (O.card:ℤ) = (A.card:ℤ)-2 := by omega
  have h1 := cross_common_row hc hS ex hs hx ey.ne.symm hxy.symm hy
  have h2 := cross_common_row hc hS ey hs hy ex.ne.symm hxy hx
  rw [if_pos ey] at h1
  rw [if_pos ex] at h2
  change Kx + CommonLoad G s y + 1 ≤ Slack G s + 1 at h1
  change Ky + CommonLoad G s x + 1 ≤ Slack G s + 1 at h2
  have hr (v : V) (hv : v ∈ O) : CommonLoad G s v ≤ Slack G s + 1 - Kx := by
    obtain ⟨hvy,hvE⟩ := mem_erase.mp hv
    obtain ⟨hvx,hvA⟩ := mem_erase.mp hvE
    have hv5 := (mem_filter.mp hvA).2
    have hvs : v ≠ s := by intro h; rw [h,hs] at hv5; omega
    have h := cross_common_row hc hS ex hs hx hvs hvx hv5
    change Kx + CommonLoad G s v + (if G.Adj s v then 1 else 0) ≤ Slack G s + 1 at h
    split_ifs at h <;> omega
  have hO := sum_le_sum (s := O) hr
  simp only [sum_const,nsmul_eq_mul] at hO
  have hsplit1 := sum_erase_add (f := CommonLoad G s) A hxA
  have hsplit2 := sum_erase_add (f := CommonLoad G s) (A.erase x) hyE
  change (∑ v ∈ O, CommonLoad G s v) + CommonLoad G s y = _ at hsplit2
  change (∑ v ∈ A, CommonLoad G s v) ≤
    (A.card:ℤ)*Slack G s + ((A.card:ℤ)-2)*(1-Kx) - Kx - Ky
  rw [hcardZ] at hO
  linarith

/-- R66 shared-mark budget, with actual pure zero/one-load supports.
The caller chooses the root attaining the larger cross-target count;
no independent-colouring losses are added. -/
theorem shared_mark_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hy : G.degree y = 5) (hxy : x ≠ y) (ex : G.Adj s x) (ey : G.Adj s y)
    (howners : neighboursIn G (FiveVertices G) s = 2) :
    6 - ((FiveVertices G).card:ℤ) -
      (((FiveVertices G).card:ℤ)-2)*(Slack G s - ((CrossTargets G s x).card:ℤ)) +
      2*neighboursIn G (DoubleFull G) s +
      ((CrossTargets G s x).card:ℤ) + ((CrossTargets G s y).card:ℤ) ≤
      ((PureOne G s).card:ℤ) + 2*((PureZero G s).card:ℤ) := by
  have hlo := common_load_lower (G := G) s
  have hup := shared_load_upper hc hS hs hx hy hxy ex ey
  have hL : 0 ≤ neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  unfold Slack at *
  linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.common_load_sum
#print axioms Main7A2.AuditSpecial.MarkedBudget.common_load_lower
#print axioms Main7A2.AuditSpecial.MarkedBudget.shared_load_upper
#print axioms Main7A2.AuditSpecial.MarkedBudget.shared_mark_budget
