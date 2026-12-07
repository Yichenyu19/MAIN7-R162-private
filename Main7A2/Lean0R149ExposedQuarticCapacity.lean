import Main7A2.CrossGroupMixedOwnerCapacity
import Main7A2.Lean2R143BoundedKernelLight
open Finset Main7 Main7A2.Lean2R143
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.CrossGroupMixed

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

private theorem sum_single_indicator (A : Finset V) (a : V) :
    (∑ v ∈ A, if v=a then (1:ℤ) else 0) =
      if a∈A then 1 else 0 := by
  classical
  by_cases ha : a∈A
  · rw [← sum_filter]
    have he : A.filter (fun v => v=a)={a} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · exact And.right
      · intro hv
        subst v
        exact ⟨ha,rfl⟩
    rw [he]
    simp [ha]
  · rw [← sum_filter]
    have he : A.filter (fun v => v=a)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvA,hva⟩ := mem_filter.mp hv
      exact ha (hva ▸ hvA)
    rw [he]
    simp [ha]
/-- Two possible quartic owners in the retained low shore. If both occur,
ordinary incidence counting suffices; if at most one occurs, the
one-owner capacity lemma applies. -/
theorem retained_owner_debt_capacity_two (A : Finset V) (N : V → Finset V)
    (x y : V) (hxy : x≠y)
    (hsize : ∀ a∈A, (N a).card=3+(if a=x ∨ a=y then 1 else 0))
    (hcap : ∀ q∈A.biUnion N, (A.filter (fun a => q∈N a)).card≤2)
    (hsmall : A.card≤4)
    (hprivate : (x∉A ∧ y∉A) → ∀ a∈A,
      ∃ q∈N a, ∀ b∈A, q∈N b → b=a) :
    2*A.card≤(A.biUnion N).card+(if x∈A then 1 else 0)+
      (if y∈A then 1 else 0) := by
  classical
  by_cases hx : x∈A
  · by_cases hy : y∈A
    · let B := A.biUnion N
      let t (q : V) := (A.filter (fun a => q∈N a)).card
      have hcount : (∑ a∈A,(N a).card)=∑ q∈B,t q := by
        calc
          _ = ∑ a∈A,∑ q∈B,if q∈N a then (1:ℕ) else 0 := by
            apply sum_congr rfl
            intro a ha
            rw [← sum_filter]
            have he : B.filter (fun q => q∈N a)=N a := by
              ext q
              exact ⟨fun h => (mem_filter.mp h).2,
                fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h⟩,h⟩⟩
            rw [he]
            simp
          _ = ∑ q∈B,∑ a∈A,if q∈N a then (1:ℕ) else 0 := by rw [sum_comm]
          _ = _ := by
            apply sum_congr rfl
            intro q hq
            rw [← sum_filter]
            simp [t]
      have hsum : (∑ a∈A,(N a).card)=3*A.card+2 := by
        calc
          _ = ∑ a∈A,(3+(if a=x then 1 else 0)+(if a=y then 1 else 0)) := by
            apply sum_congr rfl
            intro a ha
            rw [hsize a ha]
            by_cases hax : a=x <;> by_cases hay : a=y <;>
              simp [hax,hay,hxy,hxy.symm]
          _ = 3*A.card+2 := by
            rw [sum_add_distrib, sum_add_distrib]
            have hconst : (∑ a∈A,(3:ℕ))=3*A.card := by simp [mul_comm]
            have hxsum : (∑ a∈A,if a=x then (1:ℕ) else 0)=1 := by
              rw [← sum_filter]
              have he : A.filter (fun a => a=x)={x} := by
                ext z
                simp only [mem_filter,mem_singleton]
                constructor
                · exact And.right
                · intro hz
                  subst z
                  exact ⟨hx,rfl⟩
              rw [he]
              simp
            have hysum : (∑ a∈A,if a=y then (1:ℕ) else 0)=1 := by
              rw [← sum_filter]
              have he : A.filter (fun a => a=y)={y} := by
                ext z
                simp only [mem_filter,mem_singleton]
                constructor
                · exact And.right
                · intro hz
                  subst z
                  exact ⟨hy,rfl⟩
              rw [he]
              simp
            rw [hconst,hxsum,hysum]
      have hbound : (∑ q∈B,t q)≤2*B.card := by
        calc
          _ ≤ ∑ _q∈B,(2:ℕ) := sum_le_sum (fun q hq => hcap q hq)
          _ = _ := by simp [mul_comm]
      rw [hcount] at hsum
      have hineq : 3*A.card+2≤2*B.card := by omega
      have htarget : 2*A.card≤B.card+2 := by omega
      simpa [hx,hy] using htarget
    · have hsize' : ∀ a∈A,(N a).card=3+(if a=x then 1 else 0) := by
        intro a ha
        by_cases hax : a=x
        · simpa [hax] using hsize a ha
        · have hay : a≠y := by
            intro he
            exact hy (he ▸ ha)
          simpa [hax,hay] using hsize a ha
      have hpriv' : x∉A → ∀ a∈A,
          ∃ q∈N a, ∀ b∈A, q∈N b → b=a := by
        intro hnot
        exact fun a ha => ⟨(hprivate ⟨hnot,hy⟩ a ha).choose,
          (hprivate ⟨hnot,hy⟩ a ha).choose_spec.1,
          (hprivate ⟨hnot,hy⟩ a ha).choose_spec.2⟩
      have h := retained_owner_debt_capacity A N x hsize' hcap hsmall hpriv'
      simpa [hx,hy] using h
  · by_cases hy : y∈A
    · have hsize' : ∀ a∈A,(N a).card=3+(if a=y then 1 else 0) := by
        intro a ha
        by_cases hay : a=y
        · simpa [hay,or_comm] using hsize a ha
        · have hax : a≠x := by
            intro he
            exact hx (he ▸ ha)
          simpa [hay,hax] using hsize a ha
      have hpriv' : y∉A → ∀ a∈A,
          ∃ q∈N a, ∀ b∈A, q∈N b → b=a := by
        intro hnot
        exact fun a ha => ⟨(hprivate ⟨hx,hnot⟩ a ha).choose,
          (hprivate ⟨hx,hnot⟩ a ha).choose_spec.1,
          (hprivate ⟨hx,hnot⟩ a ha).choose_spec.2⟩
      have h := retained_owner_debt_capacity A N y hsize' hcap hsmall hpriv'
      simpa [hx,hy,or_comm] using h
    · have hsize' : ∀ a∈A,(N a).card=3+(if a=x then 1 else 0) := by
        intro a ha
        have hax : a≠x := fun he => hx (he ▸ ha)
        have hay : a≠y := fun he => hy (he ▸ ha)
        simp [hsize a ha,hax,hay]
      have hpriv' : x∉A → ∀ a∈A,
          ∃ q∈N a, ∀ b∈A, q∈N b → b=a := by
        intro _
        exact fun a ha => hprivate ⟨hx,hy⟩ a ha
      have h := retained_owner_debt_capacity A N x hsize' hcap hsmall hpriv'
      simpa [hx,hy] using h

/-- A two-quartic version of the R92 support-capacity inequality.
The only exceptional low owners are the two quartics a and x;
all other low owners are cubic. -/
theorem capacity_from_two_owner_data (a x b c : V)
    (hax : a≠x) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxb : x≠b) (hxc : x≠c)
    (ha4 : H.degree a=4) (hx4 : H.degree x=4)
    (hb3 : H.degree b=3) (hc3 : H.degree c=3)
    (hprofile : ∀ v, H.degree v=3 ∨ H.degree v=4 ∨ H.degree v=6)
    (hL : (univ.filter (fun v : V => H.degree v≤4))={a,b,c,x})
    (hfull : ∀ v, H.degree v≤4 → ∀ q, H.Adj v q → q∈KernelLight.Q H)
    (hcap : ∀ q, H.degree q=6 →
      ((univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)).card≤2)
    (hprivate : ∀ v, H.degree v=3 →
      ∃ q, H.Adj v q ∧ ∀ w, H.degree w=3 → H.Adj q w → w=v) :
    KernelLight.Capacity H := by
  classical
  intro X hX
  let A := X.filter (fun v => H.degree v≤4)
  let N : V → Finset V := fun v => H.neighborFinset v
  let B := A.biUnion N
  have hXeq : X=A := by
    ext v
    constructor
    · intro hv
      rcases hprofile v with h3|h4|h6
      · exact mem_filter.mpr ⟨hv,by omega⟩
      · exact mem_filter.mpr ⟨hv,by omega⟩
      · have hq : v∈KernelLight.Q H := mem_filter.mpr ⟨mem_univ _,h6⟩
        exact False.elim ((disjoint_left.mp hX) hv hq)
    · exact fun hv => (mem_filter.mp hv).1
  have hAsub : A⊆{a,b,c,x} := by
    intro v hv
    have hv' : v∈univ.filter (fun z : V => H.degree z≤4) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    rw [hL] at hv'
    exact hv'
  have hsmall : A.card≤4 := by
    have hcx : ({c,x}:Finset V).card=2 := by simp [hxc.symm]
    have hbnot : b∉({c,x}:Finset V) := by simp [hbc,hxb.symm]
    have hbcx : ({b,c,x}:Finset V).card=3 := by
      rw [card_insert_of_notMem hbnot,hcx]
    have hanot : a∉({b,c,x}:Finset V) := by simp [hab,hac,hax]
    calc
      A.card ≤ ({a,b,c,x}:Finset V).card := card_le_card hAsub
      _ = 4 := by rw [card_insert_of_notMem hanot,hbcx]
  have hsize : ∀ v∈A,(N v).card=3+(if v=a ∨ v=x then 1 else 0) := by
    intro v hv
    have hvL := hAsub hv
    have hdeg := (mem_filter.mp hv).2
    simp only [mem_insert,mem_singleton] at hvL
    rcases hvL with rfl|rfl|rfl|rfl
    · simp [N,ha4,hax]
    · simp [N,hb3,hab.symm,hxb.symm]
    · simp [N,hc3,hac.symm,hxc.symm]
    · simp [N,hx4,hax.symm]
  have hcapA : ∀ q∈B,(A.filter (fun v => q∈N v)).card≤2 := by
    intro q hq
    obtain ⟨v,hv,hvq⟩ := mem_biUnion.mp hq
    have hqQ : q∈KernelLight.Q H :=
      hfull v (mem_filter.mp hv).2 q ((H.mem_neighborFinset v q).1 hvq)
    have hq6 := (mem_filter.mp hqQ).2
    have hsub : A.filter (fun w => q∈N w) ⊆
        (univ.filter (fun w : V => H.degree w≤4)).filter (H.Adj q) := by
      intro w hw
      obtain ⟨hwA,hwq⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hwA).2⟩,
        (H.mem_neighborFinset w q).1 hwq |>.symm⟩
    exact (card_le_card hsub).trans (hcap q hq6)
  have hprivateA : (a∉A ∧ x∉A) → ∀ v∈A,
      ∃ q∈N v, ∀ w∈A, q∈N w → w=v := by
    intro hnone v hv
    have hvL := hAsub hv
    have hv3 : H.degree v=3 := by
      simp only [mem_insert,mem_singleton] at hvL
      rcases hvL with h|h|h|h
      · exact False.elim (hnone.1 (h ▸ hv))
      · exact h.symm ▸ hb3
      · exact h.symm ▸ hc3
      · exact False.elim (hnone.2 (h ▸ hv))
    obtain ⟨q,hq,huniq⟩ := hprivate v hv3
    refine ⟨q,(H.mem_neighborFinset v q).2 hq,?_⟩
    intro w hw hwq
    exact huniq w (by
      have hwL := hAsub hw
      simp only [mem_insert,mem_singleton] at hwL
      rcases hwL with h|h|h|h
      · exact False.elim (hnone.1 (h ▸ hw))
      · exact h.symm ▸ hb3
      · exact h.symm ▸ hc3
      · exact False.elim (hnone.2 (h ▸ hw))) ((H.mem_neighborFinset w q).1 hwq).symm
  have hbudget := retained_owner_debt_capacity_two A N a x hax hsize hcapA hsmall hprivateA
  have hBsupport : B=KernelLight.support H X := by
    ext q
    constructor
    · intro hq
      obtain ⟨v,hv,hqv⟩ := mem_biUnion.mp hq
      have hqQ := hfull v (mem_filter.mp hv).2 q ((H.mem_neighborFinset v q).1 hqv)
      exact mem_filter.mpr ⟨hqQ,v,hXeq ▸ hv,(H.mem_neighborFinset v q).1 hqv |>.symm⟩
    · intro hq
      obtain ⟨hqQ,v,hv,e⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨v,hXeq ▸ hv,(H.mem_neighborFinset v q).2 e.symm⟩
  have hdebt : (∑ v∈X,(5-(H.degree v:ℤ))) =
      2*(A.card:ℤ) - (if a∈A then 1 else 0) - (if x∈A then 1 else 0) := by
    rw [hXeq]
    calc
      _ = ∑ v∈A,((2:ℤ)-(if v=a ∨ v=x then 1 else 0)) := by
        apply sum_congr rfl
        intro v hv
        have hvL := hAsub hv
        simp only [mem_insert,mem_singleton] at hvL
        rcases hvL with h|h|h|h
        · subst v
          simp [ha4,hax]
        · subst v
          simp [hb3,hab.symm,hxb.symm]
        · subst v
          simp [hc3,hac.symm,hxc.symm]
        · subst v
          simp [hx4,hax.symm]
      _ = _ := by
        rw [sum_sub_distrib]
        have hconst : (∑ _v∈A,(2:ℤ))=2*(A.card:ℤ) := by simp [mul_comm]
        have hmark : (∑ v∈A,(if v=a ∨ v=x then (1:ℤ) else 0)) =
            (if a∈A then 1 else 0)+(if x∈A then 1 else 0) := by
          have hp (v : V) : (if v=a ∨ v=x then (1:ℤ) else 0) =
              (if v=a then 1 else 0)+(if v=x then 1 else 0) := by
            by_cases hva : v=a <;> by_cases hvx : v=x <;> simp [hva,hvx,hax,hax.symm]
          rw [sum_congr rfl (fun v _ => hp v),sum_add_distrib,
            sum_single_indicator,sum_single_indicator]
        rw [hconst,hmark]
        ring
  have hbudgetZ : 2*(A.card:ℤ) ≤ (B.card:ℤ) +
      (if a∈A then 1 else 0)+(if x∈A then 1 else 0) := by
    exact_mod_cast hbudget
  rw [hdebt,← hBsupport]
  omega

end Main7A2.CrossGroupMixed

#print axioms Main7A2.CrossGroupMixed.capacity_from_two_owner_data
