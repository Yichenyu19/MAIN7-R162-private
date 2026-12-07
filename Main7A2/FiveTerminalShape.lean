import Main7A2.FiveOppositePatterns

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The two opposite single donors give an exact five-terminal enumeration. -/
theorem five_terminal_enumeration {d e x i j k l : V}
    (P : FiveDonorPattern G d x i j) (Q : FiveDonorPattern G e x k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (ht : (twoSet G).card = 5) :
    twoSet G = {x,i,j,k,l} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h
    · exact h.symm ▸ ((mem_twoSet G x).2 (P.met_degree P.met_x))
    · exact h.symm ▸ ((mem_twoSet G i).2 (P.met_degree P.met_i))
    · exact h.symm ▸ ((mem_twoSet G j).2 (P.met_degree P.met_j))
    · exact h.symm ▸ ((mem_twoSet G k).2 (Q.met_degree Q.met_i))
    · exact h.symm ▸ ((mem_twoSet G l).2 (Q.met_degree Q.met_j))
  · simp [ht,P.xi,P.xj,P.ij,Q.xi,Q.xj,Q.ij,hik,hil,hjk,hjl]

namespace FiveDonorPattern
variable {G} {f x i j : V} (P : FiveDonorPattern G f x i j)
include P

theorem double_of_met_ne_single {v : V} (hv : v ∈ metTerminals G f) (hne : v ≠ x) :
    DonorDouble G f v := by
  rw [P.met_eq] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact False.elim (hne h)
  · exact h.symm ▸ P.double_i
  · exact h.symm ▸ P.double_j

theorem swap_double : FiveDonorPattern G f x j i := by
  refine ⟨P.xj,P.xi,P.ij.symm,?_,P.single,P.double_j,P.double_i⟩
  rw [P.met_eq]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

end FiveDonorPattern

/-- No donor may be double at the root after opposite rigid pairs
cover all nonroot terminals. -/
theorem saturated_no_double_root (hc : SevenCritical G)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hall : fiveDonors G = donorSet G)
    {d e x i j k l : V} (hd : d ∈ donorSet G) (he : e ∈ donorSet G)
    (P : FiveDonorPattern G d x i j) (Q : FiveDonorPattern G e x k l)
    (L : TerminalLegs G x) (hda : G.Adj d L.first) (heb : G.Adj e L.second)
    (henum : twoSet G = {x,i,j,k,l})
    {f : V} (hf : f ∈ donorSet G) : ¬ DonorDouble G f x := by
  classical
  intro hdouble
  have hf5 := ((mem_fiveDonors G f).1 (hall.symm ▸ hf)).2
  obtain ⟨y,m,n,R⟩ := five_donor_pattern G hc (cross f hf) (kite f hf) hf5
  have ⟨hi,hj⟩ := opposite_five_avoids_pair G hc P R
    (cross d hd) (kite d hd) (cross f hf) (kite f hf) L hda (hdouble _ L.e₂)
  have ⟨hk,hl⟩ := opposite_five_avoids_pair G hc Q R
    (cross e he) (kite e he) (cross f hf) (kite f hf) L.flip heb (hdouble _ L.e₁)
  have hs : metTerminals G f ⊆ {x} := by
    intro v hv
    have hT : v ∈ twoSet G := (mem_twoSet G v).2 ((mem_metTerminals G f v).1 hv).1
    rw [henum] at hT
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hi hv)
    · exact False.elim (hj hv)
    · exact False.elim (hk hv)
    · exact False.elim (hl hv)
  have hcard := Finset.card_le_card hs
  rw [R.met_card,Finset.card_singleton] at hcard
  omega

/-- Every donor seeing one fixed root parent is double at both
members of its corresponding rigid pair. -/
theorem saturated_donor_on_side (hc : SevenCritical G)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hall : fiveDonors G = donorSet G)
    {d e x i j k l : V} (hd : d ∈ donorSet G) (he : e ∈ donorSet G)
    (P : FiveDonorPattern G d x i j) (Q : FiveDonorPattern G e x k l)
    (L : TerminalLegs G x) (hda : G.Adj d L.first) (heb : G.Adj e L.second)
    (henum : twoSet G = {x,i,j,k,l})
    {f : V} (hf : f ∈ donorSet G) (hfa : G.Adj f L.first) :
    DonorDouble G f i ∧ DonorDouble G f j := by
  classical
  have hf5 := ((mem_fiveDonors G f).1 (hall.symm ▸ hf)).2
  obtain ⟨y,m,n,R⟩ := five_donor_pattern G hc (cross f hf) (kite f hf) hf5
  obtain ⟨hk,hl⟩ := opposite_five_avoids_pair G hc Q R
    (cross e he) (kite e he) (cross f hf) (kite f hf) L.flip heb hfa
  have hn := saturated_no_double_root G hc cross kite hall hd he P Q L hda heb henum hf
  have hx := P.met_degree P.met_x
  have hxm := (mem_metTerminals G f x).2 ⟨hx,L.first,L.e₁,hfa⟩
  have R' := five_pattern_at_single G R hxm hn
  have hs : metTerminals G f ⊆ {x,i,j} := by
    intro v hv
    have hT : v ∈ twoSet G := (mem_twoSet G v).2 ((mem_metTerminals G f v).1 hv).1
    rw [henum] at hT
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact False.elim (hk hv)
    · exact False.elim (hl hv)
  have hset : metTerminals G f = {x,i,j} := Finset.eq_of_subset_of_card_le hs
    (by simp [R.met_card,P.xi,P.xj,P.ij])
  have hi : i ∈ metTerminals G f := by rw [hset]; simp
  have hj : j ∈ metTerminals G f := by rw [hset]; simp
  exact ⟨R'.double_of_met_ne_single hi P.xi.symm,
    R'.double_of_met_ne_single hj P.xj.symm⟩

end Main7A2
