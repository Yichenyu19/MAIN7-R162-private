import Main7A2.CollabMinFourEqualityCertificates
set_option maxHeartbeats 4000000
namespace Main7A2.Collab.OneTwoCertificates

theorem fin6_cases (i : Fin 6) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  fin_cases i <;> decide

def partnerList10 (f : Fin 6 → Fin 6) : List Nat :=
  [(f 0).val,(f 1).val,(f 2).val,(f 3).val,(f 4).val,(f 5).val]

theorem equality_partner_lists (f : Fin 6 → Fin 6)
    (hfix : ∀ i, f i≠i) (hinv : ∀ i, f (f i)=i) :
    partnerList10 f ∈ [[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4],[2,4,0,5,1,3],[2,5,0,4,3,1],[3,2,1,0,5,4],[3,4,5,0,1,2],[3,5,4,0,2,1],[4,2,1,5,0,3],[4,3,5,1,0,2],[4,5,3,2,0,1],[5,2,1,4,3,0],[5,3,4,1,2,0],[5,4,3,2,1,0]] := by
  rcases fin6_cases (f 0) with h0|h0|h0|h0|h0|h0
  · exact (hfix 0 h0).elim
  · have h1 : f 1=(0:Fin 6) := by simpa only [h0] using hinv 0
    rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
    · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
      rw [h0] at hh
      exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
    · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
      rw [h1] at hh
      exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
    · exact (hfix 2 h2).elim
    · have h3 : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
      rcases fin6_cases (f 4) with h4|h4|h4|h4|h4|h4
      · have hh : f 0=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h0] at hh
        exact ((by decide : (1:Fin 6) ≠ 4) hh).elim
      · have hh : f 1=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h1] at hh
        exact ((by decide : (0:Fin 6) ≠ 4) hh).elim
      · have hh : f 2=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h2] at hh
        exact ((by decide : (3:Fin 6) ≠ 4) hh).elim
      · have hh : f 3=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h3] at hh
        exact ((by decide : (2:Fin 6) ≠ 4) hh).elim
      · exact (hfix 4 h4).elim
      · have h5 : f 5=(4:Fin 6) := by simpa only [h4] using hinv 4
        simp only [partnerList10,h0,h1,h2,h3,h4,h5]
        decide
    · have h4 : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (4:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have hh : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h4] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
      · have h5 : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h1,h2,h4,h3,h5]
        decide
    · have h5 : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (5:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have h4 : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h1,h2,h5,h3,h4]
        decide
      · have hh : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h5] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
  · have h2 : f 2=(0:Fin 6) := by simpa only [h0] using hinv 0
    rcases fin6_cases (f 1) with h1|h1|h1|h1|h1|h1
    · have hh : f 0=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h0] at hh
      exact ((by decide : (2:Fin 6) ≠ 1) hh).elim
    · exact (hfix 1 h1).elim
    · have hh : f 2=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h2] at hh
      exact ((by decide : (0:Fin 6) ≠ 1) hh).elim
    · have h3 : f 3=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 4) with h4|h4|h4|h4|h4|h4
      · have hh : f 0=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h0] at hh
        exact ((by decide : (2:Fin 6) ≠ 4) hh).elim
      · have hh : f 1=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h1] at hh
        exact ((by decide : (3:Fin 6) ≠ 4) hh).elim
      · have hh : f 2=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h2] at hh
        exact ((by decide : (0:Fin 6) ≠ 4) hh).elim
      · have hh : f 3=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h3] at hh
        exact ((by decide : (1:Fin 6) ≠ 4) hh).elim
      · exact (hfix 4 h4).elim
      · have h5 : f 5=(4:Fin 6) := by simpa only [h4] using hinv 4
        simp only [partnerList10,h0,h2,h1,h3,h4,h5]
        decide
    · have h4 : f 4=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (4:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have hh : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h4] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
      · have h5 : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h2,h1,h4,h3,h5]
        decide
    · have h5 : f 5=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (5:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have h4 : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h2,h1,h5,h3,h4]
        decide
      · have hh : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h5] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
  · have h3 : f 3=(0:Fin 6) := by simpa only [h0] using hinv 0
    rcases fin6_cases (f 1) with h1|h1|h1|h1|h1|h1
    · have hh : f 0=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h0] at hh
      exact ((by decide : (3:Fin 6) ≠ 1) hh).elim
    · exact (hfix 1 h1).elim
    · have h2 : f 2=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 4) with h4|h4|h4|h4|h4|h4
      · have hh : f 0=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h0] at hh
        exact ((by decide : (3:Fin 6) ≠ 4) hh).elim
      · have hh : f 1=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h1] at hh
        exact ((by decide : (2:Fin 6) ≠ 4) hh).elim
      · have hh : f 2=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h2] at hh
        exact ((by decide : (1:Fin 6) ≠ 4) hh).elim
      · have hh : f 3=(4:Fin 6) := by simpa only [h4] using hinv 4
        rw [h3] at hh
        exact ((by decide : (0:Fin 6) ≠ 4) hh).elim
      · exact (hfix 4 h4).elim
      · have h5 : f 5=(4:Fin 6) := by simpa only [h4] using hinv 4
        simp only [partnerList10,h0,h3,h1,h2,h4,h5]
        decide
    · have hh : f 3=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h3] at hh
      exact ((by decide : (0:Fin 6) ≠ 1) hh).elim
    · have h4 : f 4=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (3:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (4:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have hh : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h3] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
      · have hh : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h4] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
      · have h5 : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h3,h1,h4,h2,h5]
        decide
    · have h5 : f 5=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (3:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (5:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have hh : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h3] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
      · have h4 : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h3,h1,h5,h2,h4]
        decide
      · have hh : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h5] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
  · have h4 : f 4=(0:Fin 6) := by simpa only [h0] using hinv 0
    rcases fin6_cases (f 1) with h1|h1|h1|h1|h1|h1
    · have hh : f 0=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h0] at hh
      exact ((by decide : (4:Fin 6) ≠ 1) hh).elim
    · exact (hfix 1 h1).elim
    · have h2 : f 2=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (4:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have hh : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h4] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
      · have h5 : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h4,h1,h2,h3,h5]
        decide
    · have h3 : f 3=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (4:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (3:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have hh : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h3] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
      · have hh : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h4] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
      · have h5 : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h4,h1,h3,h2,h5]
        decide
    · have hh : f 4=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h4] at hh
      exact ((by decide : (0:Fin 6) ≠ 1) hh).elim
    · have h5 : f 5=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (4:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (5:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have h3 : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h4,h1,h5,h2,h3]
        decide
      · have hh : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h4] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
      · have hh : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h5] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
  · have h5 : f 5=(0:Fin 6) := by simpa only [h0] using hinv 0
    rcases fin6_cases (f 1) with h1|h1|h1|h1|h1|h1
    · have hh : f 0=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h0] at hh
      exact ((by decide : (5:Fin 6) ≠ 1) hh).elim
    · exact (hfix 1 h1).elim
    · have h2 : f 2=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 3) with h3|h3|h3|h3|h3|h3
      · have hh : f 0=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h0] at hh
        exact ((by decide : (5:Fin 6) ≠ 3) hh).elim
      · have hh : f 1=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h1] at hh
        exact ((by decide : (2:Fin 6) ≠ 3) hh).elim
      · have hh : f 2=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h2] at hh
        exact ((by decide : (1:Fin 6) ≠ 3) hh).elim
      · exact (hfix 3 h3).elim
      · have h4 : f 4=(3:Fin 6) := by simpa only [h3] using hinv 3
        simp only [partnerList10,h0,h5,h1,h2,h3,h4]
        decide
      · have hh : f 5=(3:Fin 6) := by simpa only [h3] using hinv 3
        rw [h5] at hh
        exact ((by decide : (0:Fin 6) ≠ 3) hh).elim
    · have h3 : f 3=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (5:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (3:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have hh : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h3] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
      · have h4 : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h5,h1,h3,h2,h4]
        decide
      · have hh : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h5] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
    · have h4 : f 4=(1:Fin 6) := by simpa only [h1] using hinv 1
      rcases fin6_cases (f 2) with h2|h2|h2|h2|h2|h2
      · have hh : f 0=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h0] at hh
        exact ((by decide : (5:Fin 6) ≠ 2) hh).elim
      · have hh : f 1=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h1] at hh
        exact ((by decide : (4:Fin 6) ≠ 2) hh).elim
      · exact (hfix 2 h2).elim
      · have h3 : f 3=(2:Fin 6) := by simpa only [h2] using hinv 2
        simp only [partnerList10,h0,h5,h1,h4,h2,h3]
        decide
      · have hh : f 4=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h4] at hh
        exact ((by decide : (1:Fin 6) ≠ 2) hh).elim
      · have hh : f 5=(2:Fin 6) := by simpa only [h2] using hinv 2
        rw [h5] at hh
        exact ((by decide : (0:Fin 6) ≠ 2) hh).elim
    · have hh : f 5=(1:Fin 6) := by simpa only [h1] using hinv 1
      rw [h5] at hh
      exact ((by decide : (0:Fin 6) ≠ 1) hh).elim

theorem equality_cases_cover (f : Fin 6 → Fin 6)
    (hfix : ∀ i, f i≠i) (hinv : ∀ i, f (f i)=i) :
    ∃ c∈equalityCases10, ∀ i : Fin 6, c.1[i.val]! = (f i).val := by
  have hm := equality_partner_lists f hfix hinv
  change partnerList10 f ∈ equalityCases10.map Prod.fst at hm
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  refine ⟨c,hc,?_⟩
  intro i
  rw [he]
  fin_cases i <;> rfl

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.equality_cases_cover
