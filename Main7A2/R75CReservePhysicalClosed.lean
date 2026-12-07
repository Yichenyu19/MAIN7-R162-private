import Main7A2.R75CReserveZero
import Main7A2.R74CReserveSixShore
import Main7A2.CollabAugmentTutte
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All six physical Tutte shore sizes in A2 are excluded.
The physical obstruction is the sole remaining input to the bridge. -/
theorem r75c_reserve_obstruction_impossible (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (hodd : Odd (Fintype.card V)) {q q' : V}
    (hq : G.degree q=7) (hq' : G.degree q'=7) (e : G.Adj q q')
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5)
    (hchoose : Fintype.card V=13 → ∀ B, ReserveSixSet G q B → q'∈B)
    {ι : Type*} [Fintype ι] (P : ReserveObstruction G q q' ι) : False := by
  classical
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have ha := r72c_five_count_ge_two hc hS hmin
  have ha2 (h : (degreeClass G 5).card=2) : Fintype.card V=9 :=
    (r72c_two_five_odd_profile hc hS hmin h hodd).2.1
  have hsub : ({q,q'}:Finset V) ⊆ P.shore := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact P.left_mem
    · rw [mem_singleton] at h
      rw [h]
      exact P.right_mem
  have hz2 := card_le_card hsub
  rw [card_pair e.ne] at hz2
  have hU := P.blocks_lower 1 (fun i => P.block_pos i)
  have ht := P.total_bound
  have hcount := P.count
  have hz7 : P.shore.card≤7 := by omega
  by_cases h2 : P.shore.card=2
  · exact P.shore_two_impossible hc hmin hn ha ha2 hq hq' e.ne hthree hb h2
  by_cases h3 : P.shore.card=3
  · exact P.shore_three_impossible hmin hn ha ha2 hq hq' e.ne hb h3
  by_cases h4 : P.shore.card=4
  · exact P.shore_four_impossible hc hS hmin hn ha ha2 h4
  by_cases h5 : P.shore.card=5
  · exact P.shore_five_impossible hmin hn hb h5
  by_cases h6 : P.shore.card=6
  · exact P.shore_six_impossible hc hS hmin hn ha ha2 hq hthree hb h6
  exact P.shore_seven_impossible hn hb hchoose (by omega)

/-- Uniform specified high-edge selection, at every allowed odd order. -/
theorem r75c_choose_high_edge (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (hodd : Odd (Fintype.card V)) :
    ∃ q q', G.Adj q q' ∧ HighFiveContact G q ∧ G.degree q'=7 ∧
      (Fintype.card V=13 → ∀ B, ReserveSixSet G q B → q'∈B) := by
  classical
  obtain ⟨q,hq,hthree,b,eb,hb5⟩ := r73c_odd_high_exists hc hS hmin hodd
  by_cases h13 : Fintype.card V=13
  · have ha := r72c_five_count_ge_two hc hS hmin
    have ha3 : 3≤(degreeClass G 5).card := by
      by_contra hn
      have h2 : (degreeClass G 5).card=2 := by omega
      have h9 := (r72c_two_five_odd_profile hc hS hmin h2 hodd).2.1
      omega
    obtain ⟨q',e,hq',hchoose⟩ := r71c_choose_high_neighbour hc hS hmin h13 ha3 hq hthree eb hb5
    exact ⟨q,q',e,⟨hq,hthree,b,eb,hb5⟩,hq',fun _ => hchoose⟩
  · have h3 := hthree
    rw [r35c_neighboursIn_card] at h3
    obtain ⟨q',hq'⟩ := card_pos.mp (show 0 < ((degreeClass G 7).filter (G.Adj q)).card by omega)
    exact ⟨q,q',(mem_filter.mp hq').2,⟨hq,hthree,b,eb,hb5⟩,
      (mem_degreeClass G q' 7).1 (mem_filter.mp hq').1,fun h => False.elim (h13 h)⟩

end Main7A2
#print axioms Main7A2.r75c_reserve_obstruction_impossible
#print axioms Main7A2.r75c_choose_high_edge
