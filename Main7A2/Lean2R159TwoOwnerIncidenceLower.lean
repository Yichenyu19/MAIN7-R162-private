import Main7A2.Lean2R159TwoOwnerIncidenceUpper
open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mark_subset_six : MarkedSix G⊆degreeClass G 6 := filter_subset _ _

theorem six_row_subset (x : V) : ThreeOwnerSixRow G x⊆degreeClass G 6 := by
  intro s hs
  exact (mem_degreeClass G s 6).2 (mem_filter.mp hs).2

theorem incidence_lower_marked (hc : SevenCritical G) :
    2*((degreeClass G 6).card:ℤ)+(MarkedSix G).card≤
      edgesBetween G (degreeClass G 6) (degreeClass G 7) := by
  classical
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let M := MarkedSix G
  have hrow (s : V) (hs : s∈W) :
      (2:ℤ)+(if s∈M then 1 else 0)≤neighboursIn G Q s := by
    have ds := (mem_degreeClass G s 6).1 hs
    by_cases hm : s∈M
    · obtain ⟨_,x,dx,e⟩ := mem_filter.mp hm
      have h := full_count_val G hc e
      rw [dx] at h
      rw [if_pos hm]
      change 2+1≤neighboursIn G (degreeClass G 7) s
      omega
    · rw [if_neg hm]
      have hnon : (G.neighborFinset s).Nonempty := by
        apply card_pos.mp
        rw [G.card_neighborFinset_eq_degree,ds]
        omega
      obtain ⟨v,hv⟩ := hnon
      have h := full_count_two G hc ((G.mem_neighborFinset s v).1 hv)
      change 2≤neighboursIn G Q s at h
      omega
  have hh := sum_le_sum (s:=W) hrow
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter] at hh
  have he : W.filter (fun s => s∈M)=M := by
    ext s
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨mark_subset_six h,h⟩⟩
  rw [he,sum_const,nsmul_eq_mul,mul_one] at hh
  change (W.card:ℤ)*2+(M.card:ℤ)≤edgesBetween G W Q at hh
  simpa [mul_comm] using hh

theorem absent_row_bound (W D : Finset V) (s : V)
    (hD : D⊆W) (habs : ∀ t∈D, ¬ G.Adj s t) :
    neighboursIn G W s+(D.card:ℤ)≤(W.card:ℤ) := by
  have hd : Disjoint (W.filter (G.Adj s)) D := by
    apply disjoint_left.mpr
    intro t ht htd
    exact habs t htd (mem_filter.mp ht).2
  have hh := card_le_card (union_subset (filter_subset (G.Adj s) W) hD)
  rw [card_union_of_disjoint hd] at hh
  rw [r35c_neighboursIn_card]
  omega

/-- A singleton mark on one side has no edges to the other mark row.
Count every missing undirected cross edge twice in the degree sum. -/
theorem incidence_lower_cross (hc : SevenCritical G) (hS : defectSum G≤2)
    (s₀ : V) (Y : Finset V) (hs₀ : s₀∈degreeClass G 6)
    (hY : Y⊆degreeClass G 6) (hnot : s₀∉Y)
    (hcross : ∀ t∈Y, ¬ G.Adj s₀ t) :
    ((degreeClass G 6).card:ℤ)*(7-(degreeClass G 6).card)+2*(Y.card:ℤ)≤
      edgesBetween G (degreeClass G 6) (degreeClass G 7)+
      edgesBetween G (FiveVertices G) (degreeClass G 6) := by
  classical
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let A := FiveVertices G
  have hrow (s : V) (hs : s∈W) :
      7-(W.card:ℤ)+(if s=s₀ then (Y.card:ℤ) else 0)+(if s∈Y then 1 else 0)≤
      neighboursIn G Q s+neighboursIn G A s := by
    have ds := (mem_degreeClass G s 6).1 hs
    have hl := nonfull_low_zero hc hS (v:=s) (by omega)
    have hd := four_class_degree hc s
    rw [ds,hl] at hd
    change 0+neighboursIn G A s+neighboursIn G W s+neighboursIn G Q s=6 at hd
    have hcap : neighboursIn G W s+1+
        (if s=s₀ then (Y.card:ℤ) else 0)+(if s∈Y then 1 else 0)≤(W.card:ℤ) := by
      by_cases he : s=s₀
      · subst s
        rw [if_pos rfl,if_neg hnot]
        have h := absent_row_bound (G:=G) W (insert s₀ Y) s₀ (insert_subset hs₀ hY)
          (fun t ht => by
            rcases mem_insert.mp ht with he|he
            · subst t; exact fun e => e.ne rfl
            · exact hcross t he)
        rw [card_insert_of_notMem hnot] at h
        omega
      · rw [if_neg he]
        by_cases hy : s∈Y
        · rw [if_pos hy]
          have h := absent_row_bound (G:=G) W {s,s₀} s
            (by intro t ht; simp only [mem_insert,mem_singleton] at ht; rcases ht with rfl|rfl <;> assumption)
            (fun t ht => by
              simp only [mem_insert,mem_singleton] at ht
              rcases ht with rfl|rfl
              · exact fun e => e.ne rfl
              · exact fun e => hcross s hy e.symm)
          rw [card_pair he] at h
          omega
        · rw [if_neg hy]
          have h := absent_row_bound (G:=G) W {s} s (singleton_subset_iff.mpr hs)
            (fun t ht => by rw [mem_singleton.mp ht]; exact fun e => e.ne rfl)
          rw [card_singleton] at h
          omega
    omega
  have hh := sum_le_sum (s:=W) hrow
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter] at hh
  have hYe : W.filter (fun s => s∈Y)=Y := by
    ext s
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hY h,h⟩⟩
  rw [← sum_filter,hYe] at hh
  have hsume : W.filter (fun s => s=s₀)={s₀} := by
    ext s
    simp only [mem_filter,mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hs₀,h⟩⟩
  rw [hsume] at hh
  simp only [sum_const,nsmul_eq_mul,card_singleton,Nat.cast_one,one_mul,mul_one] at hh
  change (W.card:ℤ)*(7-(W.card:ℤ))+(Y.card:ℤ)+Y.card≤
    edgesBetween G W Q+edgesBetween G W A at hh
  rw [edgesBetween_comm G W A] at hh
  linarith

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.incidence_lower_marked
#print axioms Main7A2.Lean2R159.incidence_lower_cross
