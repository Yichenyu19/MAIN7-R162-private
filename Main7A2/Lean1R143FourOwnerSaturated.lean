import Main7A2.Lean1R143HighCountCubic
import Main7A2.R62CSaturatedPrivatePair
import Main7A2.R55CK45Entry

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A pure row of load four meets every owner when there are four. -/
theorem four_load_all_owners (hA : (FiveVertices G).card = 4)
    {w : V} (hw : 4 ≤ neighboursIn G (FiveVertices G) w) :
    ∀ y ∈ FiveVertices G, G.Adj y w := by
  rw [r35c_neighboursIn_card] at hw
  have he : (FiveVertices G).filter (G.Adj w) = FiveVertices G :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro y hy
  exact (mem_filter.mp (he.symm ▸ hy)).2.symm

/-- A saturated pure row forces all four owner rows to be full. -/
theorem four_owner_q4_all_full (hc : SevenCritical G)
    (hA : (FiveVertices G).card=4) {w : V} (hw : w ∈ PureOwned G)
    (h4 : 4 ≤ neighboursIn G (FiveVertices G) w) :
    ∀ y ∈ FiveVertices G, ∀ v, G.Adj y v → G.degree v = 7 := by
  have dw := (mem_degreeClass G w 7).1 (mem_filter.mp (mem_filter.mp hw).1).1
  have hlow := (mem_filter.mp (mem_filter.mp hw).1).2
  have hs := lowHits_split (G:=G) w
  intro y hy
  have ey := four_load_all_owners hA h4 y hy
  exact r64_saturated_five_all_full hc (mem_filter.mp hy).2
    ((mem_fullNeighbours G y w).2 ⟨ey,dw⟩) (by omega)

/-- If one pure row is saturated, all four pure rows are saturated.
This follows from exact charge, full degree and the mixed count. -/
theorem four_owner_q4_pure_complete (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card=4)
    (hσ : (∑ y ∈ FiveVertices G, clmzCharge G y)=2)
    (hb : (MixedOwned G).card=4)
    (hall : ∀ y ∈ FiveVertices G, ∀ v, G.Adj y v → G.degree v=7) :
    (PureOwned G).card=4 ∧
      ∀ y ∈ FiveVertices G, ∀ w ∈ PureOwned G, G.Adj y w := by
  classical
  have hcI := Main7A2.Lean2R158.mixed_credit_sum hc hS
  rw [hσ,hA,hb] at hcI
  norm_num at hcI
  have hP : (PureOwned G).card=4 := by
    have hh : ((PureOwned G).card:ℚ)=4 := by linarith
    exact_mod_cast hh
  have hzero (d : ℕ) (hd : d ≠ 7) : edgesBetween G (FiveVertices G) (degreeClass G d)=0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro y hy
    rw [r35c_neighboursIn_card]
    have he : (degreeClass G d).filter (G.Adj y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hd (((mem_degreeClass G w d).1 (mem_filter.mp hw).1).symm.trans
        (hall y hy w (mem_filter.mp hw).2))
    simp [he]
  have h55 : edgesBetween G (FiveVertices G) (FiveVertices G)=0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro y hy
    rw [r35c_neighboursIn_card]
    have he : (FiveVertices G).filter (G.Adj y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have d := hall y hy v (mem_filter.mp hv).2
      have dv := (mem_filter.mp (mem_filter.mp hv).1).2
      omega
    simp [he]
  have hmi : edgesBetween G (MixedOwned G) (FiveVertices G)=4 := by
    unfold edgesBetween
    rw [sum_congr rfl (fun w hw => (r97_mixed_exact hc hS hw).2.1),
      sum_const,nsmul_eq_mul,hb]
    norm_num
  have hj := five_degree_identity hc hS
    (fun _ _ dx dy e => r44c_no_tight45 G hc hS dy dx e.symm)
  rw [h55,hzero 6 (by decide),hA,edgesBetween_comm G (FiveVertices G) (degreeClass G 7),
    incidence_partition,hmi] at hj
  have hi : edgesBetween G (PureOwned G) (FiveVertices G)=16 := by omega
  have hcap (w : V) : neighboursIn G (FiveVertices G) w ≤ 4 := by
    rw [r35c_neighboursIn_card]
    have hh := card_filter_le (FiveVertices G) (G.Adj w)
    omega
  refine ⟨hP,?_⟩
  intro y hy w hw
  have he := sum_erase_add (PureOwned G) (neighboursIn G (FiveVertices G)) hw
  have hrest := sum_le_sum (s:=(PureOwned G).erase w) (fun v _ => hcap v)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hw,hP] at hrest
  norm_num at hrest
  change (∑ v ∈ PureOwned G, neighboursIn G (FiveVertices G) v)=16 at hi
  exact four_load_all_owners hA (by omega) y hy

/-- Any full neighbour outside the complete pure support set is
mixed and consequently meets only one owner. -/
theorem owner_outside_pure_is_mixed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y w : V} (hy : y ∈ FiveVertices G) (hw : w ∈ fullNeighbours G y)
    (hn : w ∉ PureOwned G) :
    w ∈ MixedOwned G := by
  obtain ⟨e,d⟩ := (mem_fullNeighbours G y w).1 hw
  have hf : 0 < neighboursIn G (FiveVertices G) w := by
    rw [r35c_neighboursIn_card]
    have hh := card_pos.mpr (show ((FiveVertices G).filter (G.Adj w)).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,e.symm⟩⟩)
    omega
  have hl : 0 ≤ neighboursIn G (Low G) w := by
    rw [r35c_neighboursIn_card]
    positivity
  have hpos : 0 < neighboursIn G (Low G) w := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G w 7).2 d,by omega⟩,hf⟩)
  exact mem_filter.mpr ⟨(mem_degreeClass G w 7).2 d,hf,hpos⟩

/-- Four common pure rows with an extra full neighbour per owner
give the actual private-pair geometry required by R62C. Here
private refers to the two-row restriction, not to the lowHits size. -/
theorem four_owner_complete_pure_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card=4)
    (hP : (PureOwned G).card=4)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hall : ∀ y ∈ FiveVertices G, ∀ v, G.Adj y v → G.degree v=7)
    (hcommon : ∀ y ∈ FiveVertices G, ∀ w ∈ PureOwned G, G.Adj y w) : False := by
  classical
  let A := FiveVertices G
  let Y := PureOwned G
  change A.card = 4 at hA
  change Y.card = 4 at hP
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card<A.card by simp; omega)
  have hyx : y≠x := fun h => hyn (by simp [h])
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset V).card<A.card by rw [card_pair hyx.symm]; omega)
  have hax : a≠x := fun h => han (by simp [h])
  have hay : a≠y := fun h => han (by simp [h])
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,a}:Finset V).card<A.card by
      have h := card_insert_le x ({y,a}:Finset V)
      rw [card_pair hay.symm] at h
      omega)
  have hbx : b≠x := fun h => hbn (by simp [h])
  have hby : b≠y := fun h => hbn (by simp [h])
  have hba : b≠a := fun h => hbn (by simp [h])
  have deg (v : V) (hv : v∈A) : G.degree v=5 := (mem_filter.mp hv).2
  have full (w : V) (hw : w∈Y) : G.degree w=7 :=
    (mem_degreeClass G w 7).1 (mem_filter.mp (mem_filter.mp hw).1).1
  have make (w : V) (hw : w∈Y) : FiveSaturation G w x y a b :=
    r55c_saturation_of_four (full w hw) (deg x hx) (deg y hy) (deg a ha) (deg b hb)
      (hcommon x hx w hw).symm (hcommon y hy w hw).symm
      (hcommon a ha w hw).symm (hcommon b hb w hw).symm
      hyx hax hbx hay.symm hby.symm hba.symm
  have extra (v : V) (hv : v∈A) :
      ∃ p, p∉Y ∧ G.neighborFinset v=insert p Y ∧ p∈MixedOwned G := by
    have hd : (G.neighborFinset v).card=5 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree,deg v hv]
    have hsub : Y⊆G.neighborFinset v := fun w hw =>
      (G.mem_neighborFinset v w).2 (hcommon v hv w hw)
    obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
      (show Y.card<(G.neighborFinset v).card by rw [hd]; exact (by omega))
    have he : G.neighborFinset v=insert p Y := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset hp hsub
      · rw [hd,card_insert_of_notMem hpn]
        exact (by omega)
    have ep := (G.mem_neighborFinset v p).1 hp
    have dp := hall v hv p ep
    exact ⟨p,hpn,he,owner_outside_pure_is_mixed hc hS hv
      ((mem_fullNeighbours G v p).2 ⟨ep,dp⟩) hpn⟩
  obtain ⟨p,hpn,hxN,hpm⟩ := extra x hx
  obtain ⟨q,hqn,hyN,hqm⟩ := extra y hy
  have ep : G.Adj x p := by
    apply (G.mem_neighborFinset x p).1
    rw [hxN]
    simp
  have eq : G.Adj y q := by
    apply (G.mem_neighborFinset y q).1
    rw [hyN]
    simp
  have hpq : p≠q := by
    intro h
    have htwo : ({x,y}:Finset V) ⊆ (FiveVertices G).filter (G.Adj p) := by
      intro v hv
      rcases mem_insert.mp hv with hv | hv
      · exact mem_filter.mpr ⟨hv.symm ▸ hx,hv.symm ▸ ep.symm⟩
      · rw [mem_singleton] at hv
        subst v
        exact mem_filter.mpr ⟨hy,h.symm ▸ eq.symm⟩
    have hh := card_le_card htwo
    rw [card_pair hyx.symm] at hh
    have hm := (r97_mixed_exact hc hS hpm).2.1
    rw [r35c_neighboursIn_card] at hm
    omega
  obtain ⟨s,hs⟩ := card_pos.mp (show 0<Y.card by omega)
  obtain ⟨r,hr,hrn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s}:Finset V).card<Y.card by simp; omega)
  have hrs : r≠s := fun h => hrn (by simp [h])
  have hf : ∀ v ∈ insert p (insert q Y), G.degree v=7 := by
    intro v hv
    rcases mem_insert.mp hv with hv | hv
    · exact hv.symm ▸ hall x hx p ep
    · rcases mem_insert.mp hv with hv | hv
      · exact hv.symm ▸ hall y hy q eq
      · exact full v hv
  exact r62c_saturated_private_pair_exclusion hc (make s hs) (make r hr) hrs
    hyx.symm (hind x hx y hy) (deg y hy) hs hpn hqn hpq hxN hyN hf

theorem four_owner_q4_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card=4)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hσ : (∑ y ∈ FiveVertices G, clmzCharge G y)=2)
    (hb : (MixedOwned G).card=4)
    {w : V} (hw : w∈PureOwned G) (h4 : 4≤neighboursIn G (FiveVertices G) w) : False := by
  have hall := four_owner_q4_all_full hc hA hw h4
  obtain ⟨hP,hcommon⟩ := four_owner_q4_pure_complete hc hS hA hσ hb hall
  exact four_owner_complete_pure_impossible hc hS hA hP hind hall hcommon

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.four_owner_q4_impossible
