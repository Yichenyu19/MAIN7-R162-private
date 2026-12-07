import Main7A2.Lean2EqualityFinalLight

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean1R1Physical
open Main7A2.Lean2Equality.Physical (owner_mem owner_capacity quartic_receipt_local_proved QuarticReceiptLocal)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem owner_pos {a q : V} (hd : G.degree a=3 ∨ G.degree a=4)
    (hq : q∈row G a) : 0<(owners G q).card :=
  card_pos.mpr ⟨a,owner_mem.mpr ⟨((G.mem_neighborFinset a q).1 (mem_filter.mp hq).1).symm,hd⟩⟩

/-- Local R1 quartic lower bound, directly instantiated from lean2's
certified physical saturation interface. No additional mathematical input. -/
theorem quartic_receipt_nine (hc : SixCritical G) {a : V} (ha : G.degree a=4) :
    9≤receipt G a := by
  classical
  let F := row G a
  have hlocal := quartic_receipt_local_proved hc
  have hF : 2≤F.card := hlocal.full_two a ha
  by_cases htwo : F.card=2
  · have hpoint (q : V) (hq : q∈F) : 6≤6/(owners G q).card := by
      rw [hlocal.two_private a ha htwo q hq]
    have hsum : 6*F.card≤∑ q∈F,6/(owners G q).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s:=F) hpoint)
    change 9≤∑ q∈F,6/(owners G q).card
    omega
  · have hF3 : 3≤F.card := by omega
    by_cases hcrowd : ∃ q∈F,(owners G q).card=3
    · obtain ⟨q,hq,hq3⟩ := hcrowd
      have hpoint (p : V) (hp : p∈F.erase q) : 6≤6/(owners G p).card := by
        rw [hlocal.crowd_private a ha q hq hq3 p (mem_erase.mp hp).2 (mem_erase.mp hp).1]
      have hsum : 6*(F.erase q).card≤∑ p∈F.erase q,6/(owners G p).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (s:=F.erase q) hpoint)
      have hE : (F.erase q).card+1=F.card := card_erase_add_one hq
      have hsplit : (∑ p∈F.erase q,6/(owners G p).card)+6/(owners G q).card
          =∑ p∈F,6/(owners G p).card := sum_erase_add _ _ hq
      rw [hq3] at hsplit
      change 9≤∑ p∈F,6/(owners G p).card
      omega
    · have hpoint (q : V) (hq : q∈F) : 3≤6/(owners G q).card := by
        have hp := owner_pos (Or.inr ha) hq
        have hc3 := hlocal.owner_cap a ha q hq
        have hn : (owners G q).card≠3 := fun h => hcrowd ⟨q,hq,h⟩
        have h : (owners G q).card=1 ∨ (owners G q).card=2 := by omega
        rcases h with h|h <;> simp [h]
      have hsum : 3*F.card≤∑ q∈F,6/(owners G q).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (s:=F) hpoint)
      change 9≤∑ q∈F,6/(owners G q).card
      omega

theorem quartic_receipt_twelve (hc : SixCritical G) {a : V}
    (ha : G.degree a=4) (hF : (row G a).card=2) : 12≤receipt G a := by
  have hlocal := quartic_receipt_local_proved hc
  have hp (q : V) (hq : q∈row G a) : 6≤6/(owners G q).card := by
    rw [hlocal.two_private a ha hF q hq]
  have hsum : 6*(row G a).card≤∑ q∈row G a,6/(owners G q).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s:=row G a) hp)
  change 12≤∑ q∈row G a,6/(owners G q).card
  omega

/-- Cubic payment from two genuinely private supports, with the
owner cap automatically discharged by actual VAL. -/
theorem cubic_receipt_fifteen_of_private (hc : SixCritical G)
    {a : V} (ha : G.degree a=3) (hF : (row G a).card=3)
    (hpriv : ∃ p q : V,p≠q ∧ p∈row G a ∧ q∈row G a ∧
      (owners G p).card=1 ∧ (owners G q).card=1) : 15≤receipt G a := by
  classical
  let F := row G a
  obtain ⟨p,q,hpq,hp,hq,hp1,hq1⟩ := hpriv
  let P := F.filter (fun q => (owners G q).card=1)
  have hP : 2≤P.card := by
    have hs : ({p,q}:Finset V)⊆P := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact mem_filter.mpr ⟨hp,hp1⟩
      · exact mem_filter.mpr ⟨hq,hq1⟩
    have h := card_le_card hs
    rw [card_pair hpq] at h
    exact h
  have hpoint (w : V) (hw : w∈F) :
      3+(if w∈P then 3 else 0)≤6/(owners G w).card := by
    have ham : a∈owners G w := owner_mem.mpr
      ⟨((G.mem_neighborFinset a w).1 (mem_filter.mp hw).1).symm,Or.inl ha⟩
    have hcap := (owner_capacity hc w).2 a ham ha
    have hpos := card_pos.mpr ⟨a,ham⟩
    by_cases h : w∈P
    · simp [h,(mem_filter.mp h).2]
    · have hn : (owners G w).card≠1 := fun e => h (mem_filter.mpr ⟨hw,e⟩)
      have h2 : (owners G w).card=2 := by omega
      simp [h,h2]
  have hsum := sum_le_sum (s:=F) hpoint
  have hfilter : F.filter (fun w => w∈P)=P := by
    ext w
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have hsplit : (∑ w∈F,(3+(if w∈P then 3 else 0):Nat))=3*F.card+3*P.card := by
    rw [sum_add_distrib,←sum_filter,hfilter]
    simp [Nat.mul_comm]
  rw [hsplit] at hsum
  change 15≤∑ q∈F,6/(owners G q).card
  change F.card=3 at hF
  omega

end Main7A2.Lean1R1Physical
#print axioms Main7A2.Lean1R1Physical.quartic_receipt_nine
#print axioms Main7A2.Lean1R1Physical.quartic_receipt_twelve
#print axioms Main7A2.Lean1R1Physical.cubic_receipt_fifteen_of_private
