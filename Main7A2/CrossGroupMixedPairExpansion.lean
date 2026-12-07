import Main7A2.CrossGroupMixedPairGeometry
open Finset
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Uniform two-owner expansion from the quartic support budget and
column capacity. There is one five-owner x and k=2 or 3 quartic owners. -/
theorem full_high_pair_expansion (Q : Finset V) (N : W → Finset V)
    (x : W) (k : ℕ) (hk : k=2 ∨ k=3)
    (hW : Fintype.card W=k+1) (hQ : Q.card=2*k+3)
    (hx : (N x).card=5) (hfour : ∀ a≠x, (N a).card=4)
    (hsub : ∀ a, N a⊆Q)
    (hcap : ∀ q∈Q, (univ.filter (fun a : W => q∈N a)).card≤2)
    (hbudget : ∀ a≠x, (N a∩((univ.erase x).erase a).biUnion N).card≤2) :
    ∀ a b : W, a≠b → k+4≤(N a∪N b).card := by
  classical
  have hno (a b c : W) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
      ∀ q∈N a, q∈N b → q∉N c := by
    intro q hqa hqb hqc
    have hs : ({a,b,c}:Finset W)⊆univ.filter (fun u => q∈N u) := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,hqa⟩
      · exact mem_filter.mpr ⟨mem_univ _,hqb⟩
      · exact mem_filter.mpr ⟨mem_univ _,hqc⟩
    have h3 : ({a,b,c}:Finset W).card=3 := by
      simp [card_insert_of_notMem,hab,hac,hbc]
    have h := (card_le_card hs).trans (hcap q (hsub a hqa))
    omega
  have hshared (a b : W) (ha : a≠x) (hb : b≠x) (hab : a≠b) :
      (N a∩N b).card≤2 := by
    apply le_trans (card_le_card _) (hbudget a ha)
    intro q hq
    refine mem_inter.mpr ⟨(mem_inter.mp hq).1,?_⟩
    exact mem_biUnion.mpr ⟨b,by simp [hb,hab.symm],(mem_inter.mp hq).2⟩
  have hshared2 (a b c : W) (ha : a≠x) (hb : b≠x) (hc : c≠x)
      (hab : a≠b) (hac : a≠c) :
      (N a∩(N b∪N c)).card≤2 := by
    apply le_trans (card_le_card _) (hbudget a ha)
    intro q hq
    refine mem_inter.mpr ⟨(mem_inter.mp hq).1,?_⟩
    rcases mem_union.mp (mem_inter.mp hq).2 with h|h
    · exact mem_biUnion.mpr ⟨b,by simp [hb,hab.symm],h⟩
    · exact mem_biUnion.mpr ⟨c,by simp [hc,hac.symm],h⟩
  have hother (a : W) (ha : a≠x) : ∃ b : W, b≠x ∧ b≠a := by
    have hs : ({x,a}:Finset W).card < (univ:Finset W).card := by
      rw [card_univ]
      have he : ({x,a}:Finset W).card=2 := by simp [ha.symm]
      rcases hk with h|h <;> omega
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hs
    exact ⟨b,fun h => hb (by simp [h]),fun h => hb (by simp [h])⟩
  have hthird (a b : W) (ha : a≠x) (hb : b≠x) (hab : a≠b) (hk3 : k=3) :
      ∃ c : W, c≠x ∧ c≠a ∧ c≠b := by
    have hs : ({x,a,b}:Finset W).card < (univ:Finset W).card := by
      rw [card_univ,hW,hk3]
      have he : ({x,a,b}:Finset W).card=3 := by
        simp [card_insert_of_notMem,ha.symm,hb.symm,hab]
      omega
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hs
    exact ⟨c,fun h => hc (by simp [h]),fun h => hc (by simp [h]),fun h => hc (by simp [h])⟩
  have htwo (a b : W) (ha : a≠x) (hb : b≠x) (hab : a≠b) (hk2 : k=2) :
      6≤(N a∪N b).card ∧ 6≤(N a∪N x).card ∧ 6≤(N b∪N x).card :=
    two_quartic_pair_geometry Q (N a) (N b) (N x) (by omega)
      (hfour a ha) (hfour b hb) hx (hsub a) (hsub b)
      (hshared a b ha hb hab) (hno a b x hab ha hb)
  have htri (a b c : W) (ha : a≠x) (hb : b≠x) (hc : c≠x)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hk3 : k=3) :
      (N a∩N b).card=1 ∧ (N a∩N c).card=1 ∧ (N b∩N c).card=1 :=
    three_quartic_overlap_triangle Q (N a) (N b) (N c) (by omega)
      (hfour a ha) (hfour b hb) (hfour c hc) (hsub a) (hsub b) (hsub c)
      (hno a b c hab hac hbc) (hshared2 a b c ha hb hc hab hac)
      (hshared2 b a c hb ha hc hab.symm hbc)
      (hshared2 c a b hc ha hb hac.symm hbc.symm)
  have hmixed (a : W) (ha : a≠x) : k+4≤(N a∪N x).card := by
    obtain ⟨b,hb,hba⟩ := hother a ha
    rcases hk with hk2|hk3
    · have h := (htwo a b ha hb hba.symm hk2).2.1
      omega
    · obtain ⟨c,hc,hca,hcb⟩ := hthird a b ha hb hba.symm hk3
      obtain ⟨hi,hj,_⟩ := htri a b c ha hb hc hba.symm hca.symm hcb.symm hk3
      have hD : ∀ q∈N a, q∈N b∪N c → q∉N x := by
        intro q hqa hq
        rcases mem_union.mp hq with h|h
        · exact hno a b x hba.symm ha hb q hqa h
        · exact hno a c x hca.symm ha hc q hqa h
      have h := triangle_five_pair (N a) (N b) (N c) (N x)
        (hfour a ha) hx hi hj (hno a b c hba.symm hca.symm hcb.symm) hD
      omega
  intro a b hab
  by_cases ha : a=x
  · subst a
    rw [union_comm]
    exact hmixed b hab.symm
  by_cases hb : b=x
  · subst b
    exact hmixed a ha
  rcases hk with hk2|hk3
  · have h := (htwo a b ha hb hab hk2).1
    omega
  · obtain ⟨c,hc,hca,hcb⟩ := hthird a b ha hb hab hk3
    have hi := (htri a b c ha hb hc hab hca.symm hcb.symm hk3).1
    have hu := card_union_add_card_inter (N a) (N b)
    have hda := hfour a ha
    have hdb := hfour b hb
    omega
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_high_pair_expansion
