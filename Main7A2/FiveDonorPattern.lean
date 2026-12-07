import Main7A2.PhysicalRigidDonor
open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

structure FiveDonorPattern (d x i j : V) : Prop where
  xi : x ≠ i
  xj : x ≠ j
  ij : i ≠ j
  met_eq : metTerminals G d = {x,i,j}
  single : ¬ DonorDouble G d x
  double_i : DonorDouble G d i
  double_j : DonorDouble G d j

theorem five_donor_pattern (hc : SevenCritical G) {d : V}
    (cross : (metPairs G d).RootCross) (kite : (metPairs G d).RootKite)
    (hfive : (allParentHits G d).card = 5) :
    ∃ x i j, FiveDonorPattern G d x i j := by
  classical
  let A := metPairs G d
  obtain ⟨h3,h2⟩ := (all_parent_hits_le_five G hc cross kite).2 hfive
  have hcard : Fintype.card (metTerminals G d) = 3 := by
    simpa only [Fintype.card_coe] using h3
  have hd : A.doubleSet.card = 2 := h2
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show A.doubleSet.card < (univ : Finset (metTerminals G d)).card by
      rw [hd,Finset.card_univ,hcard]; decide)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.doubleSet.card by omega)
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (metTerminals G d)).card < A.doubleSet.card by simp [hd])
  have hri : r ≠ i := fun e => hr (e.symm ▸ hi)
  have hrj : r ≠ j := fun e => hr (e.symm ▸ hj)
  have hij : i ≠ j := fun e => hji (by simp [e])
  have hxi : r.val ≠ i.val := fun e => hri (Subtype.ext e)
  have hxj : r.val ≠ j.val := fun e => hrj (Subtype.ext e)
  have hij' : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  have he : ({r.val,i.val,j.val} : Finset V) = metTerminals G d := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · exact h.symm ▸ r.property
      · exact h.symm ▸ i.property
      · exact h.symm ▸ j.property
    · simp [h3,hxi,hxj,hij']
  refine ⟨r.val,i.val,j.val,hxi,hxj,hij',he.symm,?_,?_,?_⟩
  · intro h
    exact hr ((A.mem_doubleSet r).2 ((donorDouble_iff_index G d r).2 h))
  · exact (donorDouble_iff_index G d i).1 ((A.mem_doubleSet i).1 hi)
  · exact (donorDouble_iff_index G d j).1 ((A.mem_doubleSet j).1 hj)

theorem met_double_forces_rigid (hc : SevenCritical G) {d x i j a : V}
    (cross : (metPairs G d).RootCross)
    (hx : x ∈ metTerminals G d) (hi : i ∈ metTerminals G d) (hj : j ∈ metTerminals G d)
    (hix : i ≠ x) (hjx : j ≠ x) (hij : i ≠ j)
    (hdi : DonorDouble G d i) (hdj : DonorDouble G d j)
    (ha : G.Adj x a) : RigidAt G x a i j := by
  let r : metTerminals G d := ⟨x,hx⟩
  let u : metTerminals G d := ⟨i,hi⟩
  let v : metTerminals G d := ⟨j,hj⟩
  let A := metPairs G d
  have he := A.double_forces_rigid hc cross (r := r) (i := u) (j := v)
    (fun e => hix (congrArg Subtype.val e))
    (fun e => hjx (congrArg Subtype.val e))
    (fun e => hij (congrArg Subtype.val e))
    ((donorDouble_iff_index G d u).2 hdi) ((donorDouble_iff_index G d v).2 hdj)
  exact rigidAt_any_root_parent hc (A.degree_two r) (A.degree_two u) (A.degree_two v)
    hix hjx (A.legs r).e₁ ha he

theorem met_rigid_cross_forbidden (hc : SevenCritical G) {d x a u v z : V}
    (cross : (metPairs G d).RootCross)
    (hx : x ∈ metTerminals G d) (hu : u ∈ metTerminals G d)
    (hz : z ∈ metTerminals G d)
    (hux : u ≠ x) (hzx : z ≠ x)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hv : G.degree v = 2) (hvx : v ≠ x)
    (ha : G.Adj x a) (he : RigidAt G x a u v) : False := by
  let r : metTerminals G d := ⟨x,hx⟩
  let i : metTerminals G d := ⟨u,hu⟩
  let j : metTerminals G d := ⟨z,hz⟩
  let A := metPairs G d
  have hr := rigidAt_any_root_parent hc (A.degree_two r) (A.degree_two i) hv
    hux hvx ha (A.legs r).e₁ he
  exact A.rigid_cross_forbidden hc cross (r := r) (i := i) (j := j)
    (fun e => hux (congrArg Subtype.val e))
    (fun e => hzx (congrArg Subtype.val e))
    (fun e => huz (congrArg Subtype.val e)) huv hvz hr

theorem met_rigid_kite_forbidden (hc : SevenCritical G) {d x a u v : V}
    (kite : (metPairs G d).RootKite)
    (hx : x ∈ metTerminals G d) (hu : u ∈ metTerminals G d)
    (hv : v ∈ metTerminals G d)
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (hdx : DonorDouble G d x) (hdv : DonorDouble G d v)
    (ha : G.Adj x a) (he : RigidAt G x a u v) : False := by
  let r : metTerminals G d := ⟨x,hx⟩
  let i : metTerminals G d := ⟨u,hu⟩
  let j : metTerminals G d := ⟨v,hv⟩
  let A := metPairs G d
  have hr := rigidAt_any_root_parent hc (A.degree_two r) (A.degree_two i) (A.degree_two j)
    hux hvx ha (A.legs r).e₁ he
  exact A.rigid_kite_forbidden hc kite (r := r) (i := i) (j := j)
    (fun e => hux (congrArg Subtype.val e))
    (fun e => hvx (congrArg Subtype.val e))
    (fun e => huv (congrArg Subtype.val e))
    ((donorDouble_iff_index G d r).2 hdx) ((donorDouble_iff_index G d j).2 hdv) hr

end Main7A2
