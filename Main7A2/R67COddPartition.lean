import Main7A2.R66CMinFiveDichotomyClosed
import Main7A2.AuditR90MarkedSlot
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial SmallEvenTutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every vertex has at most four degree-five neighbours. -/
theorem r67c_five_load_le_four (hc : SevenCritical G) (v : V) :
    neighboursIn G (degreeClass G 5) v ≤ 4 := by
  classical
  let A := (degreeClass G 5).filter (G.Adj v)
  let Q := (degreeClass G 7).filter (G.Adj v)
  rw [r35c_neighboursIn_card]
  change (A.card:ℤ) ≤ 4
  by_contra hn
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  have hu5 := (mem_degreeClass G u 5).1 (mem_filter.mp hu).1
  have hq := full_count_val G hc (mem_filter.mp hu).2
  rw [hu5,r35c_neighboursIn_card] at hq
  change 8 ≤ (5:ℤ)+(Q.card:ℤ) at hq
  have hd : Disjoint A Q := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h5 := (mem_degreeClass G w 5).1 (mem_filter.mp hw).1
    have h7 := (mem_degreeClass G w 7).1 (mem_filter.mp hw').1
    omega
  have hs : A ∪ Q ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact (G.mem_neighborFinset v w).2 (mem_filter.mp h).2
    · exact (G.mem_neighborFinset v w).2 (mem_filter.mp h).2
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree] at hh
  have hcap := hc.max_degree_le v
  omega

/-- Tutte obstruction after deleting one vertex, expressed directly
on the original graph with that vertex already in the shore.
No good-neighbour or density input is needed. -/
theorem r67c_odd_partition_impossible {ι : Type*} [Fintype ι]
    {Z : Finset V} (P : TuttePartition G Z ι)
    (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V ≤ 13) {v : V} (hv : v ∈ Z)
    (hodd : ∀ i, Odd (P.blocks i).card)
    (hgap : Z.card < Fintype.card ι) : False := by
  classical
  have hcZ := P.card_eq
  have hpos : 0 < Z.card := card_pos.mpr ⟨v,hv⟩
  have hp (i : ι) : 0 < (P.blocks i).card := by obtain ⟨k,hk⟩ := hodd i; omega
  have hb (i : ι) : 6 ≤ Z.card+(P.blocks i).card := by
    obtain ⟨w,hw⟩ := card_pos.mp (hp i)
    have h := block_degree_bound P hw
    have hm := hmin w
    omega
  have lower (k : ℤ) (hk : ∀ i, k ≤ ((P.blocks i).card:ℤ)) :
      k*(Fintype.card ι:ℤ) ≤ ∑ i, ((P.blocks i).card:ℤ) := by
    simpa [mul_comm] using sum_le_sum (s := (univ : Finset ι)) (fun i _ => hk i)
  have h1 := lower 1 (fun i => by have := hp i; omega)
  have hle : Z.card ≤ 6 := by omega
  have hload := r67c_five_load_le_four hc v
  have hfive (B : Finset V) (hB : B.card ≥ 5)
      (hB5 : ∀ w ∈ B, G.degree w=5 ∧ G.Adj v w) : False := by
    have hs : B ⊆ (degreeClass G 5).filter (G.Adj v) := by
      intro w hw
      obtain ⟨hw5,e⟩ := hB5 w hw
      exact mem_filter.mpr ⟨(mem_degreeClass G w 5).2 hw5,e⟩
    have hh := card_le_card hs
    rw [r35c_neighboursIn_card] at hload
    omega
  by_cases hz1 : Z.card=1
  · have hsmall : ∃ i, (P.blocks i).card=5 := by
      by_contra hno
      have h7 := lower 7 (fun i => by
        have h := hb i
        obtain ⟨k,hk⟩ := hodd i
        have hh : (P.blocks i).card ≠ 5 := fun h => hno ⟨i,h⟩
        omega)
      omega
    obtain ⟨i,hi⟩ := hsmall
    apply hfive (P.blocks i) (by omega)
    intro w hw
    have h := block_degree_bound P hw
    have hm := hmin w
    have hw5 : G.degree w=5 := by omega
    refine ⟨hw5,?_⟩
    by_contra hne
    have hz : Z = {v} := eq_of_subset_of_card_le
      (show ({v}:Finset V) ⊆ Z from singleton_subset_iff.mpr hv) (by simp [hz1]) |>.symm
    have hs : G.neighborFinset w ⊆ (P.blocks i).erase w := by
      intro u hu
      have e := (G.mem_neighborFinset w u).1 hu
      rcases neighbour_inside_or_shore P hw e with h | h
      · rw [hz,mem_singleton] at h
        subst u
        exact False.elim (hne e.symm)
      · exact mem_erase.mpr ⟨e.ne.symm,h⟩
    have hh := card_le_card hs
    rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem hw,hi,hw5] at hh
    omega
  have hz5 : 5 ≤ Z.card := by
    by_contra h
    by_cases hh : Z.card ≤ 2
    · have h5 := lower 5 (fun i => by have h := hb i; obtain ⟨k,hk⟩ := hodd i; omega)
      omega
    · have h3 := lower 3 (fun i => by have h := hb i; obtain ⟨k,hk⟩ := hodd i; omega)
      omega
  let S := singletonPoints P
  let I := (univ : Finset ι).filter (fun i => (P.blocks i).card=1)
  let J := (univ : Finset ι).filter (fun i => ¬ (P.blocks i).card=1)
  have hSI : S.card=I.card := by
    unfold S singletonPoints
    rw [card_biUnion (fun i _ j _ hij => P.disjoint hij)]
    calc
      _ = ∑ _i ∈ I, 1 := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      _ = _ := by simp
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => (P.blocks i).card=1)
  change I.card+J.card=Fintype.card ι at hpart
  have hsumI : (∑ i ∈ I, ((P.blocks i).card:ℤ)) = I.card := by
    calc
      _ = ∑ _i ∈ I, (1:ℤ) := sum_congr rfl (fun i hi => by exact_mod_cast (mem_filter.mp hi).2)
      _ = _ := by simp
  have hsumJ : 3*(J.card:ℤ) ≤ ∑ i ∈ J, ((P.blocks i).card:ℤ) := by
    have hh := sum_le_sum (s := J) (f := fun _ => (3:ℤ))
      (g := fun i => ((P.blocks i).card:ℤ)) (fun i hi => by
        have h := (mem_filter.mp hi).2
        obtain ⟨k,hk⟩ := hodd i
        omega)
    simpa [mul_comm] using hh
  have hsplit : (∑ i ∈ I, ((P.blocks i).card:ℤ))+(∑ i ∈ J, ((P.blocks i).card:ℤ)) =
      ∑ i : ι, ((P.blocks i).card:ℤ) :=
    sum_filter_add_sum_filter_not (s := univ) (p := fun i => (P.blocks i).card=1) _
  have hdeg (w : V) (hw : w ∈ S) : G.degree w ≤ Z.card := by
    have hs : G.neighborFinset w ⊆ Z := fun u hu =>
      singleton_neighbours P hw u ((G.mem_neighborFinset w u).1 hu)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using card_le_card hs
  by_cases hz : Z.card=5
  · apply hfive S (by omega)
    intro w hw
    have hd := hdeg w hw
    have hm := hmin w
    have hw5 : G.degree w=5 := by omega
    have he : G.neighborFinset w=Z := eq_of_subset_of_card_le
      (fun u hu => singleton_neighbours P hw u ((G.mem_neighborFinset w u).1 hu))
      (by rw [SimpleGraph.card_neighborFinset_eq_degree,hw5,hz])
    exact ⟨hw5,((G.mem_neighborFinset w v).1 (he.symm ▸ hv)).symm⟩
  have hSgt : Z.card < S.card := by omega
  have hleft : 5*(S.card:ℤ) ≤ edgesBetween G S Z := by
    unfold edgesBetween
    have hp (w : V) (hw : w ∈ S) : (5:ℤ) ≤ neighboursIn G Z w := by
      rw [r35c_neighboursIn_card]
      have he : Z.filter (G.Adj w) = G.neighborFinset w := by
        ext u
        rw [mem_filter,G.mem_neighborFinset]
        exact ⟨And.right,fun e => ⟨singleton_neighbours P hw u e,e⟩⟩
      rw [he,SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hmin w
    simpa [mul_comm] using sum_le_sum (s := S) hp
  have hright : edgesBetween G Z S ≤ 5*(Z.card:ℤ) := by
    unfold edgesBetween
    have hp (w : V) (hw : w ∈ Z) : neighboursIn G S w ≤ 5 := by
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.neighborFinset w).card by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have h := hmin w; omega)
      have htwo := full_count_two G hc ((G.mem_neighborFinset w u).1 hu)
      let T := S.filter (G.Adj w)
      let U := (degreeClass G 7).filter (G.Adj w)
      have hdis : Disjoint T U := by
        apply disjoint_left.mpr
        intro u hu hu'
        have h6 := hdeg u (mem_filter.mp hu).1
        have h7 := (mem_degreeClass G u 7).1 (mem_filter.mp hu').1
        omega
      have hsub : T ∪ U ⊆ G.neighborFinset w := by
        intro u hu
        rcases mem_union.mp hu with hu | hu
        · exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        · exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
      have h := card_le_card hsub
      rw [card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree] at h
      rw [r35c_neighboursIn_card] at htwo ⊢
      change (2:ℤ) ≤ U.card at htwo
      change (T.card:ℤ) ≤ 5
      have hcap := hc.max_degree_le w
      omega
    simpa [mul_comm] using sum_le_sum (s := Z) hp
  rw [edgesBetween_comm G S Z] at hleft
  omega

end Main7A2
#print axioms Main7A2.r67c_five_load_le_four
#print axioms Main7A2.r67c_odd_partition_impossible
