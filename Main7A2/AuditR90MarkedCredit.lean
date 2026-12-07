import Main7A2.AuditR90MarkedPureCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def MixedOwned : Finset V := (degreeClass G 7).filter
  (fun v => 0 < neighboursIn G (FiveVertices G) v ∧ 0 < neighboursIn G (Low G) v)

def FiveCredit (v : V) : ℚ :=
  (neighboursIn G (FiveVertices G) v : ℚ) / ((lowHits G v).card : ℚ)

def MixedCost (v : V) : ℚ :=
  4 * FiveCredit G v - (neighboursIn G (FiveVertices G) v : ℚ)

variable {G}

theorem lowHits_split (v : V) :
    ((lowHits G v).card:ℤ) = neighboursIn G (FiveVertices G) v + neighboursIn G (Low G) v := by
  classical
  let A := (FiveVertices G).filter (G.Adj v)
  let B := (Low G).filter (G.Adj v)
  have hd : Disjoint A B := disjoint_left.mpr (fun u hu hw => by
    have h := (mem_filter.mp (mem_filter.mp hu).1).2
    have h' := (mem_filter.mp (mem_filter.mp hw).1).2
    omega)
  have he : lowHits G v = A ∪ B := by
    ext u
    rw [mem_lowHits]
    simp only [A,B,FiveVertices,Low,mem_union,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,hd⟩
      by_cases h : G.degree u = 5
      · exact .inl ⟨h,e⟩
      · exact .inr ⟨by omega,e⟩
    · rintro (⟨h,e⟩ | ⟨h,e⟩) <;> exact ⟨e,by omega⟩
  rw [he,card_union_of_disjoint hd]
  simp only [r35c_neighboursIn_card]
  norm_cast

theorem full_five_credit (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {x : V} (hx : G.degree x = 5) (v : V) :
    clmzNet G x v =
      if v ∈ degreeClass G 7 ∧ G.Adj x v then 1 / ((lowHits G v).card:ℚ) else 0 := by
  classical
  by_cases e : G.Adj x v
  · by_cases hv : G.degree v = 7
    · rw [if_pos ⟨(mem_degreeClass G v 7).2 hv,e⟩]
      unfold clmzNet
      rw [full_low_payment G hc hv e.symm (.inr hx),five_to_full_payment G hx hv e]
      simp [r67_C_empty_low_excess hc hS]
    · have hv4 : G.degree v ≠ 4 := fun h => hn45 x v hx h e
      have h4 := fun h : G.degree v = 4 => hv4 h
      have h2 : G.degree v ≠ 2 := by have h := r68_ordinary_min_degree hc hS v; omega
      have hnot : ¬ (v ∈ degreeClass G 7 ∧ G.Adj x v) :=
        fun h => hv ((mem_degreeClass G v 7).1 h.1)
      rw [if_neg hnot]
      simp [clmzNet,clmzSend,e,e.symm,hx,hv,hv4,r67_C_empty_low_excess hc hS]
  · have en : ¬ G.Adj v x := fun h => e h.symm
    simp [clmzNet,clmzSend,e,en]

/-- Aggregate true ordinary five-charge as a weighted incidence
sum over actual full vertices, including mixed supports. -/
theorem five_credit_identity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y) :
    (∑ x ∈ FiveVertices G, clmzCharge G x) + ((FiveVertices G).card:ℚ) =
      ∑ v ∈ degreeClass G 7, FiveCredit G v := by
  classical
  have hpoint (x : V) (hx : x ∈ FiveVertices G) :
      clmzCharge G x = -1 + ∑ v ∈ degreeClass G 7,
        if G.Adj x v then (1:ℚ) / ((lowHits G v).card:ℚ) else 0 := by
    have h5 := (mem_filter.mp hx).2
    rw [clmzCharge_eq_net,h5]
    norm_num
    simp_rw [full_five_credit hc hS hn45 h5]
    have hh : (∑ v : V, if v ∈ degreeClass G 7 ∧ G.Adj x v then (1:ℚ) / ((lowHits G v).card:ℚ) else 0) =
        ∑ v ∈ degreeClass G 7, if G.Adj x v then (1:ℚ) / ((lowHits G v).card:ℚ) else 0 := by
      rw [← sum_subset (subset_univ (degreeClass G 7)) (f := fun v => if v ∈ degreeClass G 7 ∧ G.Adj x v then (1:ℚ) / ((lowHits G v).card:ℚ) else 0)]
      · exact sum_congr rfl (fun v hv => by simp [hv])
      · intro v _ hv
        simp [hv]
    rw [hh]
    simp only [one_div]
  rw [sum_congr rfl hpoint,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_comm]
  have hcredit (v : V) :
      (∑ x ∈ FiveVertices G, if G.Adj x v then (1:ℚ) / ((lowHits G v).card:ℚ) else 0) =
        FiveCredit G v := by
    simp_rw [show ∀ x, G.Adj x v ↔ G.Adj v x from fun x => ⟨fun h => h.symm,fun h => h.symm⟩]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold FiveCredit
    rw [r35c_neighboursIn_card]
    push_cast
    ring
  rw [sum_congr rfl (fun v _ => hcredit v)]
  ring

/-- Payment and incidence both split into the same pure/mixed
physical support sets; all other full vertices have zero five-load. -/
theorem credit_partition :
    (∑ v ∈ degreeClass G 7, FiveCredit G v) =
      ((PureOwned G).card:ℚ) + ∑ v ∈ MixedOwned G, FiveCredit G v := by
  classical
  let P := PureOwned G
  let M := MixedOwned G
  have hp : P ⊆ degreeClass G 7 := fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1
  have hm : M ⊆ degreeClass G 7 := filter_subset _ _
  have hd : Disjoint P M := disjoint_left.mpr (fun v hv hw => by
    have h := (mem_filter.mp (mem_filter.mp hv).1).2
    have h' := (mem_filter.mp hw).2.2
    omega)
  have hzero (v : V) (hv : v ∈ degreeClass G 7) (hn : v ∉ P ∪ M) :
      FiveCredit G v = 0 := by
    have hj : neighboursIn G (FiveVertices G) v = 0 := by
      by_contra hh
      have hj : 0 < neighboursIn G (FiveVertices G) v := by
        have h : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
        omega
      have hl : 0 ≤ neighboursIn G (Low G) v := by rw [r35c_neighboursIn_card]; positivity
      by_cases h : neighboursIn G (Low G) v = 0
      · exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h⟩,hj⟩))
      · exact hn (mem_union_right _ (mem_filter.mpr ⟨hv,hj,by omega⟩))
    simp [FiveCredit,hj]
  have hP (v : V) (hv : v ∈ P) : FiveCredit G v = 1 := by
    have hj := (mem_filter.mp hv).2
    have hl := (mem_filter.mp (mem_filter.mp hv).1).2
    have h := lowHits_split (G := G) v
    have he : ((lowHits G v).card:ℚ) = (neighboursIn G (FiveVertices G) v:ℚ) := by
      exact_mod_cast (show ((lowHits G v).card:ℤ) = neighboursIn G (FiveVertices G) v by omega)
    unfold FiveCredit
    rw [he]
    exact div_self (by exact_mod_cast (ne_of_gt hj))
  rw [← sum_subset (union_subset hp hm) (fun v hv hn => hzero v hv hn),sum_union hd,
    sum_congr rfl hP,sum_const,nsmul_eq_mul,mul_one]

theorem incidence_partition :
    edgesBetween G (degreeClass G 7) (FiveVertices G) =
      edgesBetween G (PureOwned G) (FiveVertices G) + edgesBetween G (MixedOwned G) (FiveVertices G) := by
  classical
  let P := PureOwned G
  let M := MixedOwned G
  have hp : P ⊆ degreeClass G 7 := fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1
  have hm : M ⊆ degreeClass G 7 := filter_subset _ _
  have hd : Disjoint P M := disjoint_left.mpr (fun v hv hw => by
    have h := (mem_filter.mp (mem_filter.mp hv).1).2
    have h' := (mem_filter.mp hw).2.2
    omega)
  unfold edgesBetween
  rw [← sum_union hd]
  apply (sum_subset (union_subset hp hm) _).symm
  intro v hv hn
  by_contra hh
  have hj : 0 < neighboursIn G (FiveVertices G) v := by
    have h : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
    omega
  have hl : 0 ≤ neighboursIn G (Low G) v := by rw [r35c_neighboursIn_card]; positivity
  by_cases h : neighboursIn G (Low G) v = 0
  · exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h⟩,hj⟩))
  · exact hn (mem_union_right _ (mem_filter.mpr ⟨hv,hj,by omega⟩))

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.lowHits_split
#print axioms Main7A2.AuditSpecial.MarkedBudget.five_credit_identity
#print axioms Main7A2.AuditSpecial.MarkedBudget.credit_partition
#print axioms Main7A2.AuditSpecial.MarkedBudget.incidence_partition
