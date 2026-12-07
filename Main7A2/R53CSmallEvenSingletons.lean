import Main7A2.R53CSmallEvenTutte
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.SmallEvenTutte
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {ι : Type*} [Fintype ι] {Z : Finset V}
variable (P : Main7.TuttePartition G Z ι)

theorem shore_five_or_six (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V ≤ 14) (hodd : ∀ i, Odd (P.blocks i).card)
    (hgap : Z.card + 2 ≤ Fintype.card ι) : Z.card = 5 ∨ Z.card = 6 := by
  classical
  have hpos := shore_positive P hc hodd hgap
  have hsize := P.card_eq
  have hb (i : ι) : 6 ≤ Z.card + (P.blocks i).card := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P.blocks i).card by obtain ⟨k,hk⟩ := hodd i; omega)
    have h := block_degree_bound P hv
    have hm := hmin v
    omega
  have lower (k : ℤ) (hk : ∀ i, k ≤ ((P.blocks i).card:ℤ)) :
      k * (Fintype.card ι:ℤ) ≤ ∑ i, ((P.blocks i).card:ℤ) := by
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset ι)) (fun i _ => hk i))
  have h1 := lower 1 (fun i => by obtain ⟨k,hk⟩ := hodd i; omega)
  have hle : Z.card ≤ 6 := by omega
  by_contra hh
  have hsmall : Z.card ≤ 4 := by omega
  by_cases hZ : Z.card ≤ 2
  · have h5 := lower 5 (fun i => by have h := hb i; obtain ⟨k,hk⟩ := hodd i; omega)
    omega
  · have h3 := lower 3 (fun i => by have h := hb i; obtain ⟨k,hk⟩ := hodd i; omega)
    omega

def singletonPoints : Finset V :=
  (univ.filter (fun i : ι => (P.blocks i).card = 1)).biUnion P.blocks

theorem singleton_point_count (hn : Fintype.card V ≤ 14)
    (hodd : ∀ i, Odd (P.blocks i).card) (hgap : Z.card + 2 ≤ Fintype.card ι)
    (hZ : Z.card = 5 ∨ Z.card = 6) :
    Z.card < (singletonPoints P).card := by
  classical
  let I := (univ : Finset ι).filter (fun i => (P.blocks i).card = 1)
  let J := (univ : Finset ι).filter (fun i => ¬ (P.blocks i).card = 1)
  have hI : (singletonPoints P).card = I.card := by
    unfold singletonPoints
    rw [card_biUnion (fun i _ j _ hij => P.disjoint hij)]
    calc
      _ = ∑ _i ∈ I, 1 := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      _ = _ := by simp
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => (P.blocks i).card = 1)
  change I.card + J.card = Fintype.card ι at hpart
  have hsumI : (∑ i ∈ I, ((P.blocks i).card:ℤ)) = I.card := by
    calc
      _ = ∑ _i ∈ I, (1:ℤ) := sum_congr rfl (fun i hi => by exact_mod_cast (mem_filter.mp hi).2)
      _ = _ := by simp
  have hsumJ : 3*(J.card:ℤ) ≤ ∑ i ∈ J, ((P.blocks i).card:ℤ) := by
    have h := sum_le_sum (s := J) (f := fun _ => (3:ℤ))
      (g := fun i => ((P.blocks i).card:ℤ)) (fun i hi => by
        have hn1 := (mem_filter.mp hi).2
        obtain ⟨k,hk⟩ := hodd i
        omega)
    simpa [mul_comm] using h
  have hsplit : (∑ i ∈ I, ((P.blocks i).card:ℤ)) +
      (∑ i ∈ J, ((P.blocks i).card:ℤ)) = ∑ i : ι, ((P.blocks i).card:ℤ) :=
    sum_filter_add_sum_filter_not (s := univ) (p := fun i => (P.blocks i).card = 1) _
  have hc := P.card_eq
  omega

theorem singleton_neighbours {v : V} (hv : v ∈ singletonPoints P) :
    ∀ w, G.Adj v w → w ∈ Z := by
  classical
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
  have hc := (mem_filter.mp hi).2
  intro w e
  rcases neighbour_inside_or_shore P hv' e with h | h
  · exact h
  · have he := card_le_one.mp (show (P.blocks i).card ≤ 1 by omega) v hv' w h
    exact False.elim (e.ne he)

end Main7A2.SmallEvenTutte
