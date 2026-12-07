import Main7A2.R53CSmallEvenSingletons
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial SmallEvenTutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- A2 min5-dichotomy, small even-order matching clause. The physical
odd partition from Tutte's theorem is excluded by the manuscript's
shore-size cases and singleton incidence count. -/
theorem r53c_small_even_partition_impossible {ι : Type*} [Fintype ι]
    {Z : Finset V} (P : Main7.TuttePartition G Z ι)
    (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V ≤ 14) (heven : Even (Fintype.card V))
    (hodd : ∀ i, Odd (P.blocks i).card) (hgap : Z.card < Fintype.card ι) : False := by
  classical
  have hcard := P.card_eq
  have hpar : ∃ t : ℤ, (∑ i : ι, ((P.blocks i).card:ℤ)) = 2*t + Fintype.card ι := by
    have he (i : ι) : ∃ t : ℤ, ((P.blocks i).card:ℤ) = 2*t+1 := by
      obtain ⟨t,ht⟩ := hodd i
      exact ⟨t,by omega⟩
    choose f hf using he
    refine ⟨∑ i, f i,?_⟩
    simp_rw [hf,sum_add_distrib,←mul_sum]
    simp
  obtain ⟨t,ht⟩ := hpar
  obtain ⟨k,hk⟩ := heven
  have hg : Z.card+2 ≤ Fintype.card ι := by omega
  have hb := shore_five_or_six P hc hmin hn hodd hg
  let S := singletonPoints P
  have hSgt : Z.card < S.card := singleton_point_count P hn hodd hg hb
  have hdeg (v : V) (hv : v ∈ S) : G.degree v ≤ Z.card := by
    have hs : G.neighborFinset v ⊆ Z :=
      fun w hw => singleton_neighbours P hv w ((G.mem_neighborFinset v w).1 hw)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using card_le_card hs
  have hS6 (v : V) (hv : v ∈ S) : G.degree v ≤ 6 := by have h := hdeg v hv; omega
  have hleft : 5*(S.card:ℤ) ≤ edgesBetween G S Z := by
    unfold edgesBetween
    have hp (v : V) (hv : v ∈ S) : (5:ℤ) ≤ neighboursIn G Z v := by
      rw [r35c_neighboursIn_card]
      have he : Z.filter (G.Adj v) = G.neighborFinset v := by
        ext w
        rw [mem_filter,G.mem_neighborFinset]
        exact ⟨And.right,fun e => ⟨singleton_neighbours P hv w e,e⟩⟩
      rw [he,SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hmin v
    simpa [mul_comm] using sum_le_sum (s := S) hp
  have hright : edgesBetween G Z S ≤ 5*(Z.card:ℤ) := by
    unfold edgesBetween
    have hp (v : V) (hv : v ∈ Z) : neighboursIn G S v ≤ 5 := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have h := hmin v; omega)
      have htwo := full_count_two G hc ((G.mem_neighborFinset v w).1 hw)
      let Q := degreeClass G 7
      let T := S.filter (G.Adj v)
      let U := Q.filter (G.Adj v)
      have hdis : Disjoint T U := by
        apply disjoint_left.mpr
        intro u hu hu'
        have h6 := hS6 u (mem_filter.mp hu).1
        have h7 := (mem_degreeClass G u 7).1 (mem_filter.mp hu').1
        omega
      have hsub : T ∪ U ⊆ G.neighborFinset v := by
        intro u hu
        rcases mem_union.mp hu with hu | hu
        · exact (G.mem_neighborFinset v u).2 (mem_filter.mp hu).2
        · exact (G.mem_neighborFinset v u).2 (mem_filter.mp hu).2
      have h := card_le_card hsub
      rw [card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree] at h
      rw [r35c_neighboursIn_card] at htwo ⊢
      change (2:ℤ) ≤ U.card at htwo
      change (T.card:ℤ) ≤ 5
      have hcap := hc.max_degree_le v
      omega
    simpa [mul_comm] using sum_le_sum (s := Z) hp
  rw [edgesBetween_comm G S Z] at hleft
  omega

end Main7A2
#print axioms Main7A2.r53c_small_even_partition_impossible
