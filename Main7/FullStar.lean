import Main7.Kernel

open Finset

namespace Main7

variable {V : Type*} [Fintype V] {F H : SimpleGraph V}
variable [DecidableRel F.Adj] [DecidableRel H.Adj]
variable {k : ℕ}

/-- 核中的满度点要保留宿主的全部实际星边。 -/
theorem retains_star_of_degree_eq {v w : V} (hFH : F ≤ H)
    (hfull : F.degree v = k) (hcap : H.degree v ≤ k) (hvw : H.Adj v w) :
    F.Adj v w := by
  have hsub : F.neighborFinset v ⊆ H.neighborFinset v := by
    intro z hz
    exact (H.mem_neighborFinset v z).mpr (hFH ((F.mem_neighborFinset v z).mp hz))
  have hsame : F.neighborFinset v = H.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    simpa only [SimpleGraph.card_neighborFinset_eq_degree, hfull] using hcap
  apply (F.mem_neighborFinset v w).mp
  rw [hsame]
  exact (H.mem_neighborFinset v w).mpr hvw

/-- 满点候选的邻数是宿主的真邻接数。 -/
def candidateNeighbours (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (v : V) : Finset V :=
  S.filter (H.Adj v)

/-- 候选集每缩小一次，都能从真核中排除具有缺陷外邻的一批满度候选点。
邻点的满度需求在调用处给出，例如由临界邻接引理取得。 -/
theorem fullVertices_survive_forced_star_peeling (hFH : F ≤ H)
    (hcap : ∀ v, H.degree v ≤ k) (S : Finset V)
    (hcontain : ∀ v, F.degree v = k → v ∈ S)
    (need : V → ℕ)
    (henough : ∀ {u v}, F.Adj u v →
      need v ≤ (candidateNeighbours F (univ.filter fun z ↦ F.degree z = k) v).card) :
    ∀ u, F.degree u = k →
      u ∈ S ∧ ∀ v, H.Adj u v → need v ≤ (candidateNeighbours H S v).card := by
  intro u hu
  refine ⟨hcontain u hu, ?_⟩
  intro v huv
  have hkeep := retains_star_of_degree_eq hFH hu (hcap u) huv
  apply (henough hkeep).trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzfull, hzadj⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hcontain z (Finset.mem_filter.mp hzfull).2, hFH hzadj⟩

end Main7

