import Main7A2.CollabFourteenClosed
import Main7A2.R83CTwoTwoEight
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def OtherLow (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => 3≤G.degree v ∧ G.degree v≤4)

theorem other_low_card (hc : SixCritical G) :
    (OtherLow G).card=(degreeClass G 3).card+(degreeClass G 4).card := by
  classical
  have h : OtherLow G=degreeClass G 3 ∪ degreeClass G 4 := by
    ext v
    simp only [OtherLow,mem_filter,mem_univ,true_and,mem_union,mem_degreeClass]
    omega
  have hd : Disjoint (degreeClass G 3) (degreeClass G 4) := by
    apply disjoint_left.mpr
    intro v hv hw
    have h3 := (mem_degreeClass G v 3).1 hv
    have h4 := (mem_degreeClass G v 4).1 hw
    omega
  rw [h,card_union_of_disjoint hd]

theorem low_two_full_private (hc : SixCritical G) {a : V}
    (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4)
    (hf : (FullRow G a).card=2) :
    ∀ q∈FullRow G a, ∀ z, G.Adj q z → G.degree z≤4 → z=a := by
  by_cases ha : G.degree a=4
  · exact quartic_two_full_private hc ha hf
  have ha' : G.degree a=3 := by omega
  have hN : (G.neighborFinset a).card=3 := by rw [G.card_neighborFinset_eq_degree,ha']
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show (FullRow G a).card<(G.neighborFinset a).card by omega)
  have e := (G.mem_neighborFinset a b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hsum := (edge_minimal hc).adj_degree_sum_ge e
  have hcap := hc.degree_le_six b
  have hb5 : G.degree b=5 := by omega
  intro q hq z eqz hz
  obtain ⟨hqN,hq6⟩ := mem_filter.mp hq
  exact three_with_five_private hc ha' hb5 e.symm hq6
    ((G.mem_neighborFinset a q).1 hqN) eqz hz

theorem fullRow_active_subset (hc : SixCritical G) {a : V}
    (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4) :
    FullRow G a ⊆ activeSix G := by
  intro q hq
  obtain ⟨e,hq6⟩ := mem_filter.mp hq
  exact active_full_neighbour hc ha3 ha4 hq6 ((G.mem_neighborFinset a q).1 e)

theorem fullRow_active_eq (hc : SixCritical G) {a : V}
    (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4) :
    FullRow G a=(activeSix G).filter (G.Adj a) := by
  ext q
  constructor
  · intro hq
    exact mem_filter.mpr ⟨fullRow_active_subset hc ha3 ha4 hq,
      (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1⟩
  · intro hq
    obtain ⟨hq,e⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(G.mem_neighborFinset a q).2 e,
      (mem_filter.mp (mem_sdiff.mp hq).1).2⟩

/-- A bad bounded six-critical candidate with a single two-owner
cannot have a cubic or quartic with precisely two full neighbours. -/
theorem one_two_no_two_full (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {a : V} (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4) :
    3≤(FullRow G a).card := by
  classical
  have hC := two_clean_four hc (by omega)
  have hpop := active_six_card hc
  have hR : (activeSix G).card≤4 := by omega
  have hf : 2≤(FullRow G a).card := full_neighbours_two hc a
  by_contra hn
  have hf2 : (FullRow G a).card=2 := by omega
  let T := activeSix G \ FullRow G a
  have hsub := fullRow_active_subset hc ha3 ha4
  have hT : T.card+2=(activeSix G).card := by
    change (activeSix G \ FullRow G a).card+2=(activeSix G).card
    rw [← hf2]
    exact card_sdiff_add_card_eq_card hsub
  have hother (z : V) (hz : z∈OtherLow G) (hne : z≠a) :
      FullRow G z ⊆ T := by
    intro q hq
    obtain ⟨hz3,hz4⟩ := (mem_filter.mp hz).2
    refine mem_sdiff.mpr ⟨fullRow_active_subset hc hz3 hz4 hq,?_⟩
    intro hqa
    exact hne (low_two_full_private hc ha3 ha4 hf2 q hqa z
      ((G.mem_neighborFinset z q).1 (mem_filter.mp hq).1).symm hz4)
  have haL : a∈OtherLow G := mem_filter.mpr ⟨mem_univ _,ha3,ha4⟩
  have hsize : (OtherLow G).card≤2 := by
    by_contra hh
    have hzpos : 0<((OtherLow G).erase a).card := by
      rw [card_erase_of_mem haL]; omega
    obtain ⟨z,hz⟩ := card_pos.mp hzpos
    obtain ⟨hne,hzL⟩ := mem_erase.mp hz
    have hzf : 2≤(FullRow G z).card := full_neighbours_two hc z
    have hzl := card_le_card (hother z hzL hne)
    have hze : FullRow G z=T :=
      eq_of_subset_of_card_le (hother z hzL hne) (by omega)
    have hz2 : (FullRow G z).card=2 := by rw [hze]; omega
    have hL : OtherLow G ⊆ {a,z} := by
      intro w hw
      by_cases he : w=a
      · exact mem_insert.mpr (Or.inl he)
      have hwf : 2≤(FullRow G w).card := full_neighbours_two hc w
      have hwl := card_le_card (hother w hw he)
      have hwe : FullRow G w=T :=
        eq_of_subset_of_card_le (hother w hw he) (by omega)
      obtain ⟨q,hq⟩ := card_pos.mp (show 0<T.card by omega)
      have hqz : q∈FullRow G z := hze.symm ▸ hq
      have hqw : q∈FullRow G w := hwe.symm ▸ hq
      obtain ⟨hz3,hz4⟩ := (mem_filter.mp hzL).2
      have hw4 := (mem_filter.mp hw).2.2
      have hew := low_two_full_private hc hz3 hz4 hz2 q hqz w
        ((G.mem_neighborFinset w q).1 (mem_filter.mp hqw).1).symm hw4
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr hew))
    have hle := card_le_card hL
    rw [card_insert_of_notMem (by simpa using hne.symm),card_singleton] at hle
    omega
  have he := excess_layers hc
  have hl := other_low_card hc
  have hq8 : 8≤(degreeClass G 6).card := by
    have hs := card_le_card hsub
    omega
  by_cases hl1 : (OtherLow G).card≤1
  · omega
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0<((OtherLow G).erase a).card by
      rw [card_erase_of_mem haL]; omega)
    have hh := card_le_card (hother z (mem_erase.mp hz).2 (mem_erase.mp hz).1)
    have hfz : 2≤(FullRow G z).card := full_neighbours_two hc z
    omega

theorem one_two_strong_capacity (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    3*(degreeVertices G 3).card+2*(degreeVertices G 4).card≤2*(activeSix G).card := by
  classical
  let A := degreeVertices G 3
  let B := degreeVertices G 4
  let R := activeSix G
  have hrow (a : V) (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4) :
      3≤neighboursIn G R a := by
    have h := one_two_no_two_full hc h2 hQ hbad ha3 ha4
    rw [fullRow_active_eq hc ha3 ha4] at h
    rw [r35c_neighboursIn_card]
    exact_mod_cast h
  have hA (a : V) (ha : a∈A) : 3≤neighboursIn G R a := by
    have hd := (mem_filter.mp ha).2
    exact hrow a (by omega) (by omega)
  have hB (b : V) (hb : b∈B) : 3≤neighboursIn G R b := by
    have hd := (mem_filter.mp hb).2
    exact hrow b (by omega) (by omega)
  have hAS := sum_le_sum (s:=A) hA
  have hBS := sum_le_sum (s:=B) hB
  simp only [sum_const,nsmul_eq_mul] at hAS hBS
  change (A.card:ℤ)*3≤edgesBetween G A R at hAS
  change (B.card:ℤ)*3≤edgesBetween G B R at hBS
  rw [edgesBetween_comm G A R] at hAS
  rw [edgesBetween_comm G B R] at hBS
  have hcap := sum_le_sum (s:=R) (fun q _ => six_mixed_row hc q)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hcap
  change 3*edgesBetween G R A+2*edgesBetween G R B≤(R.card:ℤ)*6 at hcap
  change 3*A.card+2*B.card≤2*R.card
  omega

theorem one_two_bad_profiles (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    ((degreeClass G 3).card=2 ∧ (degreeClass G 4).card=0 ∧
      (degreeClass G 6).card=9 ∧ (activeSix G).card=3) ∨
    ((degreeClass G 3).card=2 ∧ (degreeClass G 4).card=1 ∧
      (degreeClass G 6).card=10 ∧ (activeSix G).card=4) := by
  have hC := two_clean_four hc (by omega)
  have hp := active_six_card hc
  have hs := one_two_strong_capacity hc h2 hQ hbad
  change 3*(degreeClass G 3).card+2*(degreeClass G 4).card≤2*(activeSix G).card at hs
  have he := excess_layers hc
  have hb := bad_density_profile hc hbad
  have hl := low_layers hc
  have hr : 2≤(activeSix G).card := by
    have hlow : 0<(OtherLow G).card := by
      have h := other_low_card hc
      omega
    obtain ⟨a,ha⟩ := card_pos.mp hlow
    obtain ⟨ha3,ha4⟩ := (mem_filter.mp ha).2
    exact (full_neighbours_two hc a).trans (card_le_card (fullRow_active_subset hc ha3 ha4))
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.low_two_full_private
#print axioms Main7A2.Collab.one_two_no_two_full
#print axioms Main7A2.Collab.one_two_strong_capacity
#print axioms Main7A2.Collab.one_two_bad_profiles
