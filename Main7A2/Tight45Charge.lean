import Main7A2.TightRootFullPath

open Main7 Finset
open scoped BigOperators
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The root has tight degree sum. VAL saturates the count of the
remaining neighbours, so every other neighbour is full. -/
theorem tight_other_neighbours_full (hc : SevenCritical G) {x y w : V}
    (e : G.Adj x y) (ht : G.degree x + G.degree y = 9)
    (ew : G.Adj x w) (hne : w ≠ y) : G.degree w = 7 := by
  classical
  let F := (G.neighborFinset x).filter (fun v => G.degree v = 7 ∧ v ≠ y)
  let N := (G.neighborFinset x).erase y
  have hval : 8 ≤ G.degree y + F.card := hc.vizing_adjacency e
  have hsub : F ⊆ N := by
    intro z hz
    obtain ⟨hz,_,hne⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨hne,hz⟩
  have hN := Finset.card_erase_add_one ((G.mem_neighborFinset x y).2 e)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hN
  have he : F = N := Finset.eq_of_subset_of_card_le hsub (by change ((G.neighborFinset x).erase y).card ≤ F.card; omega)
  have hmem : w ∈ N := Finset.mem_erase.mpr ⟨hne,(G.mem_neighborFinset x w).2 ew⟩
  rw [← he] at hmem
  exact (Finset.mem_filter.mp hmem).2.1

theorem tight_fullNeighbours_eq_erase (hc : SevenCritical G) {x y : V}
    (e : G.Adj x y) (ht : G.degree x + G.degree y = 9)
    (hy : G.degree y ≠ 7) :
    fullNeighbours G x = (G.neighborFinset x).erase y := by
  classical
  ext w
  rw [mem_fullNeighbours,Finset.mem_erase,G.mem_neighborFinset]
  exact ⟨fun h => ⟨fun e => hy (e ▸ h.2),h.1⟩,
    fun h => ⟨h.2,tight_other_neighbours_full G hc e ht h.2 h.1⟩⟩

/-- No nonroot support of a tight pair has a third nonfull neighbour,
provided the centre of this actual path is nonfull. -/
theorem tight_support_low_subset (hc : SevenCritical G) {x y w : V}
    (e : G.Adj x y) (ht : G.degree x + G.degree y = 9)
    (hy : G.degree y < 7) (eyw : G.Adj y w) (hwx : w ≠ x) :
    lowHits G w ⊆ {x,y} := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  intro z hz
  obtain ⟨ez,hle⟩ := (mem_lowHits G w z).1 hz
  by_contra hn
  have hxz : x ≠ z := fun h => hn (by simp [h])
  have hyz : y ≠ z := fun h => hn (by simp [h])
  have h7 := tight_path_full_of_second_nonfull hc.no_seven_colour e ht hy
    hwx.symm hxz hyz eyw ez.symm φ
  omega

theorem tight_45_support_no_C (hc : SevenCritical G) {u v w : V}
    (hu : G.degree u = 4) (hv : G.degree v = 5)
    (e : G.Adj u v) (hw : w ∈ fullNeighbours G v) : w ∉ clmzC G := by
  classical
  obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
  have hwu : w ≠ u := by intro h; rw [h,hu] at hw7; omega
  have hs := tight_support_low_subset G hc e (by omega) (by omega) evw hwu
  intro hC
  obtain ⟨_,a,b,_,ewa,ha,_,_⟩ := (mem_clmzC G w).1 hC
  have hm : a ∈ ({u,v} : Finset V) := hs ((mem_lowHits G w a).2 ⟨ewa,by omega⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h <;> subst a <;> omega

theorem tight_45_five_full_net_ge_half (hc : SevenCritical G) {u v w : V}
    (hu : G.degree u = 4) (hv : G.degree v = 5) (e : G.Adj u v)
    (hw : w ∈ fullNeighbours G v) : (1:ℚ)/2 ≤ clmzNet G v w := by
  classical
  obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
  have hwu : w ≠ u := by intro h; rw [h,hu] at hw7; omega
  have hs := tight_support_low_subset G hc e (by omega) (by omega) evw hwu
  have hcap := Finset.card_le_card hs
  have hcard : ({u,v} : Finset V).card = 2 := by simp [e.ne]
  rw [hcard] at hcap
  exact five_full_net_ge_half_of_not_C G hc hv hw7 evw hcap
    (tight_45_support_no_C G hc hu hv e hw)

/-- The quartic endpoint of a physical tight 4--5 pair is nonnegative. -/
theorem tight_45_four_nonneg (hc : SevenCritical G) {u v : V}
    (hu : G.degree u = 4) (hv : G.degree v = 5) (e : G.Adj u v) :
    0 ≤ clmzCharge G u := by
  classical
  have hfull : (fullNeighbours G u).card = 3 := by
    rw [tight_fullNeighbours_eq_erase G hc e (by omega) (by omega),
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 e),
      SimpleGraph.card_neighborFinset_eq_degree,hu]
  have hvnot : v ∉ fullNeighbours G u := by
    intro h
    have := ((mem_fullNeighbours G u v).1 h).2
    omega
  have hdis : Disjoint (fullNeighbours G u) ({v} : Finset V) := by
    simp [hvnot]
  have hb : ∀ w ∈ ({v} : Finset V), (1:ℚ)/2 ≤ clmzNet G u w := by
    intro w hw
    have he := Finset.mem_singleton.mp hw
    subst w
    have hC : u ∉ clmzC G := by intro h; have := ((mem_clmzC G u).1 h).1; omega
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4)]
    norm_num [clmzSend,e.symm,hu,hv,hC]
  have ha : ∀ w ∈ fullNeighbours G u, (1:ℚ)/2 ≤ clmzNet G u w := by
    intro w hw
    obtain ⟨euw,hw7⟩ := (mem_fullNeighbours G u w).1 hw
    have hwv : w ≠ v := by intro h; rw [h,hv] at hw7; omega
    have hs := tight_support_low_subset G hc e.symm (by omega) (by omega) euw hwv
    have hle := Finset.card_le_card hs
    have hcard : ({v,u} : Finset V).card = 2 := by simp [e.ne.symm]
    rw [hcard] at hle
    have hm := (mem_lowHits G w u).2 ⟨euw.symm,by omega⟩
    have hp := Finset.card_pos.mpr (show (lowHits G w).Nonempty from ⟨u,hm⟩)
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4),
      full_low_payment G hc hw7 euw.symm (Or.inl hu),sub_zero]
    have hcases : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
    rcases hcases with h | h <;> norm_num [h]
  have hother : ∀ w ∉ fullNeighbours G u ∪ {v}, 0 ≤ clmzNet G u w := by
    intro w _
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4),sub_zero]
    exact clmzSend_nonneg G w u
  have h := clmzCharge_lower_disjoint G u (fullNeighbours G u) {v} hdis (1/2) (1/2) ha hb hother
  rw [hfull,hu,Finset.card_singleton] at h
  norm_num at h
  exact h

/-- The five endpoint is paid at least one by a physical tight 4--5
pair, with a distinct private support forced by the 4-versus-3 count. -/
theorem tight_45_five_ge_one (hc : SevenCritical G) {u v : V}
    (hu : G.degree u = 4) (hv : G.degree v = 5) (e : G.Adj u v) :
    1 ≤ clmzCharge G v := by
  classical
  let F := fullNeighbours G v
  let U := fullNeighbours G u
  have hF : F.card = 4 := by
    dsimp [F]
    rw [tight_fullNeighbours_eq_erase G hc e.symm (by omega) (by omega),
      Finset.card_erase_of_mem ((G.mem_neighborFinset v u).2 e.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hv]
  have hU : U.card = 3 := by
    dsimp [U]
    rw [tight_fullNeighbours_eq_erase G hc e (by omega) (by omega),
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 e),
      SimpleGraph.card_neighborFinset_eq_degree,hu]
  obtain ⟨w,hw,hwu⟩ := Finset.exists_mem_notMem_of_card_lt_card (show U.card < F.card by omega)
  obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
  have hnuw : ¬ G.Adj u w := fun h => hwu ((mem_fullNeighbours G u w).2 ⟨h,hw7⟩)
  have hne : w ≠ u := by intro h; rw [h,hu] at hw7; omega
  have hs := tight_support_low_subset G hc e (by omega) (by omega) evw hne
  have hsingle : lowHits G w = {v} := by
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      have h := hs hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h | h
      · subst z; exact False.elim (hnuw ((mem_lowHits G w u).1 hz).1.symm)
      · exact h
    · intro hz
      subst z
      exact (mem_lowHits G w _).2 ⟨evw.symm,by omega⟩
  have hwNet : clmzNet G v w = 1 :=
    five_full_private_net G hc hv hw7 evw (by rw [hsingle,Finset.card_singleton])
  have huF : u ∉ F := by
    intro h
    have := ((mem_fullNeighbours G v u).1 h).2
    omega
  have huNet : clmzNet G v u = -(1/2 : ℚ) := by
    have hC : u ∉ clmzC G := by intro h; have := ((mem_clmzC G u).1 h).1; omega
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4)]
    norm_num [clmzSend,e.symm,hu,hv,hC]
  have houtside : ∀ z ∉ insert u F, 0 ≤ clmzNet G v z := by
    intro z hz
    have hzu : z ≠ u := fun h => hz (by simp [h])
    have hzF : z ∉ F := fun h => hz (Finset.mem_insert_of_mem h)
    have hn : ¬ G.Adj v z := by
      intro h
      exact hzF ((mem_fullNeighbours G v z).2 ⟨h,tight_other_neighbours_full G hc e.symm (by omega) h hzu⟩)
    unfold clmzNet
    have hsend : clmzSend G v z = 0 := by simp [clmzSend,hn]
    rw [hsend,sub_zero]
    exact clmzSend_nonneg G z v
  have hrest : (3:ℚ)/2 ≤ ∑ z ∈ F.erase w, clmzNet G v z := by
    have hcard : (F.erase w).card = 3 := by rw [Finset.card_erase_of_mem hw,hF]
    calc
      _ = ∑ z ∈ F.erase w, (1/2:ℚ) := by simp [hcard]; norm_num
      _ ≤ _ := Finset.sum_le_sum (fun z hz =>
        tight_45_five_full_net_ge_half G hc hu hv e (Finset.mem_erase.mp hz).2)
  have hsumF : ∑ z ∈ F, clmzNet G v z = clmzNet G v w + ∑ z ∈ F.erase w, clmzNet G v z := by
    conv_lhs => rw [← Finset.insert_erase hw]
    rw [Finset.sum_insert (by simp)]
  have hsub : (∑ z ∈ insert u F, clmzNet G v z) ≤ ∑ z, clmzNet G v z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ hz => houtside z hz)
  rw [Finset.sum_insert huF,huNet,hsumF,hwNet] at hsub
  rw [clmzCharge_eq_net,hv]
  norm_num
  linarith

end Main7A2
