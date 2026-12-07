import Main7.Basic
import Main7.Critical

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean2R152
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Extract named original vertices and all counts of the R147 residual,
without importing any historical charging or palette certificates. -/
theorem residual_named_profile (hc : SevenCritical G) (hS : defectSum G=2)
    (x : V) (dx : G.degree x=5)
    (hfive : ∀ v, G.degree v=5 → v=x)
    (hmin : ∀ v, 4≤G.degree v)
    (hk : (univ.filter (fun v : V => G.degree v=4)).card=3)
    (hw : (univ.filter (fun v : V => G.degree v=6)).card=0) :
    ∃ a b c : V, a≠x ∧ a≠b ∧ a≠c ∧ b≠c ∧ x≠b ∧ x≠c ∧
      G.degree a=4 ∧ G.degree b=4 ∧ G.degree c=4 ∧
      Fintype.card V=13 ∧ G.edgeFinset.card=40 ∧
      (univ.filter (fun v : V => G.degree v=7)).card=9 ∧
      (∀ v, v≠a → v≠b → v≠c → v≠x → G.degree v=7) := by
  classical
  let A := univ.filter (fun v : V => G.degree v=4)
  let Q := univ.filter (fun v : V => G.degree v=7)
  have hA : A.card=3 := hk
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset V).card<A.card by simp [hA])
  have hab : a≠b := fun h => hba (by simp [h])
  obtain ⟨c,hcA,hcn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset V).card<A.card by simp [hab,hA])
  have hac : a≠c := fun h => hcn (by simp [h])
  have hbc : b≠c := fun h => hcn (by simp [h])
  have da : G.degree a=4 := (mem_filter.mp ha).2
  have db : G.degree b=4 := (mem_filter.mp hb).2
  have dc : G.degree c=4 := (mem_filter.mp hcA).2
  have hax : a≠x := by intro h; rw [h,dx] at da; omega
  have hxb : x≠b := by intro h; rw [h,db] at dx; omega
  have hxc : x≠c := by intro h; rw [h,dc] at dx; omega
  have hAeq : A={a,b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ha
      · exact hb
      · exact hcA
    · rw [hA,card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
  have hother (v : V) (hva : v≠a) (hvb : v≠b) (hvc : v≠c) (hvx : v≠x) : G.degree v=7 := by
    have h4 : G.degree v≠4 := by
      intro h
      have hv : v∈A := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hAeq] at hv
      simpa [hva,hvb,hvc] using hv
    have h5 : G.degree v≠5 := fun h => hvx (hfive v h)
    have h6 : G.degree v≠6 := by
      intro h
      have hv : v∈univ.filter (fun v : V => G.degree v=6) :=
        mem_filter.mpr ⟨mem_univ _,h⟩
      have hp := card_pos.mpr ⟨v,hv⟩
      omega
    have hl := hmin v
    have hu := hc.max_degree_le v
    omega
  let L : Finset V := {a,b,c,x}
  have hLdeg (v : V) (hv : v∈L) : G.degree v≤5 := by
    change v∈({a,b,c,x}:Finset V) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> omega
  have hLQ : Disjoint L Q := by
    apply disjoint_left.mpr
    intro v hv hq
    have hl := hLdeg v hv
    have hq7 := (mem_filter.mp hq).2
    omega
  have hcover : L∪Q=univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true]
    by_cases hv : v∈L
    · exact Or.inl hv
    · right
      have hh : v≠a ∧ v≠b ∧ v≠c ∧ v≠x := by
        simpa [L] using hv
      exact mem_filter.mpr ⟨mem_univ _,hother v hh.1 hh.2.1 hh.2.2.1 hh.2.2.2⟩
  have hLcard : L.card=4 := by
    dsimp [L]
    rw [card_insert_of_notMem (by simp [hab,hac,hax]),
      card_insert_of_notMem (by simp [hbc,hxb.symm]),card_pair hxc.symm]
  have hN := congrArg Finset.card hcover
  rw [card_union_of_disjoint hLQ,hLcard,card_univ] at hN
  have hSL : (∑ v∈L,((G.degree v:ℤ)-6)) = -7 := by
    dsimp [L]
    rw [sum_insert (by simp [hab,hac,hax]),
      sum_insert (by simp [hbc,hxb.symm]),sum_insert (by simp [hxc.symm]),sum_singleton]
    norm_num [da,db,dc,dx]
  have hSQ : (∑ v∈Q,((G.degree v:ℤ)-6)) = (Q.card:ℤ) := by
    calc
      _ = ∑ _v∈Q,(1:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have hq7 := (mem_filter.mp hv).2
        norm_num [hq7]
      _ = _ := by simp
  have hs := hS
  unfold defectSum at hs
  rw [← hcover,sum_union hLQ,hSL,hSQ] at hs
  have hQ9 : Q.card=9 := by omega
  have hn : Fintype.card V=13 := by omega
  have he := defectSum_eq G
  rw [hS] at he
  unfold edgeCount vertexCount at he
  rw [hn] at he
  have he40 : G.edgeFinset.card=40 := by omega
  exact ⟨a,b,c,hax,hab,hac,hbc,hxb,hxc,da,db,dc,hn,he40,hQ9,hother⟩

end Main7A2.Lean2R152
#print axioms Main7A2.Lean2R152.residual_named_profile
