import Main7A2.FiveDonorPattern
open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

namespace FiveDonorPattern
variable {G} {d x i j : V} (P : FiveDonorPattern G d x i j)

include P

theorem met_x : x ∈ metTerminals G d := by rw [P.met_eq]; simp
theorem met_i : i ∈ metTerminals G d := by rw [P.met_eq]; simp
theorem met_j : j ∈ metTerminals G d := by rw [P.met_eq]; simp

theorem met_card : (metTerminals G d).card = 3 := by
  rw [P.met_eq]
  simp [P.xi,P.xj,P.ij]

theorem rigid (hc : SevenCritical G) (cross : (metPairs G d).RootCross)
    {a : V} (ha : G.Adj x a) : RigidAt G x a i j :=
  met_double_forces_rigid G hc cross P.met_x P.met_i P.met_j
    P.xi.symm P.xj.symm P.ij P.double_i P.double_j ha

theorem met_degree {u : V} (hu : u ∈ metTerminals G d) : G.degree u = 2 :=
  ((mem_metTerminals G d u).1 hu).1

end FiveDonorPattern

/-- Given a rigid pair, a five-parent donor meeting the root cannot
meet just one of the pair. -/
theorem five_met_both_or_neither (hc : SevenCritical G)
    {e x a i j : V} (cross : (metPairs G e).RootCross)
    (hcard : (metTerminals G e).card = 3)
    (hx : x ∈ metTerminals G e)
    (hi : G.degree i = 2) (hj : G.degree j = 2)
    (hxi : x ≠ i) (hxj : x ≠ j) (hij : i ≠ j)
    (ha : G.Adj x a) (hr : RigidAt G x a i j) :
    i ∈ metTerminals G e ↔ j ∈ metTerminals G e := by
  classical
  have one {u v : V} (hu : u ∈ metTerminals G e)
      (hv : G.degree v = 2) (hxu : x ≠ u) (hxv : x ≠ v)
      (huv : u ≠ v) (he : RigidAt G x a u v) :
      v ∈ metTerminals G e := by
    by_contra hn
    obtain ⟨z,hz,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x,u} : Finset V).card < (metTerminals G e).card by simp [hcard,hxu])
    have hzx : z ≠ x := fun h => hout (by simp [h])
    have hzu : z ≠ u := fun h => hout (by simp [h])
    have hvz : v ≠ z := fun h => hn (h.symm ▸ hz)
    exact met_rigid_cross_forbidden G hc cross hx hu hz hxu.symm hzx
      huv hzu.symm hvz hv hxv.symm ha he
  exact ⟨fun h => one h hj hxi hxj hij hr,
    fun h => one h hi hxj hxi hij.symm (rigidAt_symm hr)⟩

/-- An opposite parent sees no five-parent donor meeting either of
the rigid double terminals of the original five-parent donor. -/
theorem opposite_five_avoids_pair (hc : SevenCritical G)
    {d e x i j y k l : V} (P : FiveDonorPattern G d x i j)
    (Q : FiveDonorPattern G e y k l)
    (cd : (metPairs G d).RootCross) (kd : (metPairs G d).RootKite)
    (ce : (metPairs G e).RootCross) (ke : (metPairs G e).RootKite)
    (L : TerminalLegs G x)
    (hd : G.Adj d L.first) (he : G.Adj e L.second) :
    i ∉ metTerminals G e ∧ j ∉ metTerminals G e := by
  classical
  have hx := P.met_degree P.met_x
  have hi := P.met_degree P.met_i
  have hj := P.met_degree P.met_j
  have hx' := (mem_metTerminals G e x).2 ⟨hx,L.second,L.e₂,he⟩
  have hr := P.rigid hc cd L.e₁
  have hboth := five_met_both_or_neither G hc ce Q.met_card hx' hi hj
    P.xi P.xj P.ij L.e₁ hr
  have hnot : ¬ (i ∈ metTerminals G e ∧ j ∈ metTerminals G e) := by
    rintro ⟨hi',hj'⟩
    have mx := hx'
    have mi := hi'
    have mj := hj'
    rw [Q.met_eq] at mx mi mj
    simp only [Finset.mem_insert, Finset.mem_singleton] at mx mi mj
    have hcases :
        (DonorDouble G e x ∧ DonorDouble G e i) ∨
        (DonorDouble G e x ∧ DonorDouble G e j) ∨
        (DonorDouble G e i ∧ DonorDouble G e j) := by
      have hdk := Q.double_i
      have hdl := Q.double_j
      have hxi := P.xi
      have hxj := P.xj
      have hij := P.ij
      grind
    rcases hcases with h | h | h
    · exact met_rigid_kite_forbidden G hc ke hx' hj' hi' P.xj.symm P.xi.symm
        P.ij.symm h.1 h.2 L.e₁ (rigidAt_symm hr)
    · exact met_rigid_kite_forbidden G hc ke hx' hi' hj' P.xi.symm P.xj.symm
        P.ij h.1 h.2 L.e₁ hr
    · obtain ⟨a,ha⟩ := ((mem_metTerminals G d i).1 P.met_i).2
      obtain ⟨b,hb⟩ := ((mem_metTerminals G d j).1 P.met_j).2
      exact opposite_single_donors_impossible G hc hx hi hj P.xi P.xj P.ij L
        (legsOfTwo G hi ha.1) (legsOfTwo G hj hb.1) hd he
        P.double_i P.double_j h.1 h.2 cd ce kd
  exact ⟨fun hi' => hnot ⟨hi',hboth.mp hi'⟩,
    fun hj' => hnot ⟨hboth.mpr hj',hj'⟩⟩

end Main7A2
