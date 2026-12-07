import Main7A2.CrossGroupMixedActualShore
open Finset Main7
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]

/-- In the three-quartic case all nine full columns meet a quartic.
This removes the last independent minimum-degree geometry premise. -/
theorem three_quartic_cover (Q : Finset V) (N : W → Finset V) (x : W)
    (hW : Fintype.card W=4) (hQ : Q.card=9)
    (hfour : ∀ a≠x, (N a).card=4) (hsub : ∀ a, N a⊆Q)
    (hcap : ∀ q∈Q, (univ.filter (fun a : W => q∈N a)).card≤2)
    (hbudget : ∀ a≠x, (N a∩((univ.erase x).erase a).biUnion N).card≤2) :
    ∀ q∈Q, ∃ a : W, a≠x ∧ q∈N a := by
  classical
  let T := (univ : Finset W).erase x
  have hT : T.card=3 := by rw [card_erase_of_mem (mem_univ x),card_univ,hW]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset W).card<T.card by simp [hT])
  have hab : a≠b := fun h => hba (mem_singleton.mpr h.symm)
  obtain ⟨c,hc,hcn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset W).card<T.card by simp [hab,hT])
  have hac : a≠c := fun h => hcn (by simp [h])
  have hbc : b≠c := fun h => hcn (by simp [h])
  have hax := (mem_erase.mp ha).1
  have hbx := (mem_erase.mp hb).1
  have hcx := (mem_erase.mp hc).1
  have hno : ∀ q∈N a, q∈N b → q∉N c := by
    intro q hqa hqb hqc
    have hs : ({a,b,c}:Finset W)⊆univ.filter (fun u => q∈N u) := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,hqa⟩
      · exact mem_filter.mpr ⟨mem_univ _,hqb⟩
      · exact mem_filter.mpr ⟨mem_univ _,hqc⟩
    have h3 : ({a,b,c}:Finset W).card=3 := by simp [card_insert_of_notMem,hab,hac,hbc]
    have h := (card_le_card hs).trans (hcap q (hsub a hqa))
    omega
  have hbnd (i j l : W) (hi : i≠x) (hj : j≠x) (hl : l≠x)
      (hij : i≠j) (hil : i≠l) : (N i∩(N j∪N l)).card≤2 := by
    apply le_trans (card_le_card _) (hbudget i hi)
    intro q hq
    refine mem_inter.mpr ⟨(mem_inter.mp hq).1,?_⟩
    rcases mem_union.mp (mem_inter.mp hq).2 with h|h
    · exact mem_biUnion.mpr ⟨j,by simp [hj,hij.symm],h⟩
    · exact mem_biUnion.mpr ⟨l,by simp [hl,hil.symm],h⟩
  obtain ⟨hAB,hAC,hBC⟩ := three_quartic_overlap_triangle Q (N a) (N b) (N c)
    hQ (hfour a hax) (hfour b hbx) (hfour c hcx)
    (hsub a) (hsub b) (hsub c) hno
    (hbnd a b c hax hbx hcx hab hac)
    (hbnd b a c hbx hax hcx hab.symm hbc)
    (hbnd c a b hcx hax hbx hac.symm hbc.symm)
  have hI : ((N a∪N b)∩N c).card≤2 := by
    have h := hbnd c a b hcx hax hbx hac.symm hbc.symm
    rw [inter_comm]
    exact h
  have h1 := card_union_add_card_inter (N a) (N b)
  have h2 := card_union_add_card_inter (N a∪N b) (N c)
  have hda := hfour a hax
  have hdb := hfour b hbx
  have hdc := hfour c hcx
  have hU : N a∪N b∪N c=Q :=
    eq_of_subset_of_card_le (union_subset (union_subset (hsub a) (hsub b)) (hsub c)) (by omega)
  intro q hq
  rw [← hU] at hq
  rcases mem_union.mp hq with h|h
  · rcases mem_union.mp h with h|h
    · exact ⟨a,hax,h⟩
    · exact ⟨b,hbx,h⟩
  · exact ⟨c,hcx,h⟩

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.three_quartic_cover
