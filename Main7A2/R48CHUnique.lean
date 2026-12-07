import Main7A2.R48CHPairGeometry
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r48c_H_unique (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (TwoSixQuartics G).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp v hv
  by_contra hpv
  obtain ⟨hp4,hpf⟩ := mem_filter.mp hp
  obtain ⟨hv4,hvf⟩ := mem_filter.mp hv
  have dp := (mem_degreeClass G p 4).1 hp4
  have dv := (mem_degreeClass G v 4).1 hv4
  obtain ⟨x,t,hxt,hx6,ht6,epx,ept⟩ := r48c_H_two_leaves G hc hS dp hpf
  obtain ⟨a,b,hab,ha6,hb6,eva,evb⟩ := r48c_H_two_leaves G hc hS dv hvf
  have hcross (s r : V) (hs : G.degree s = 6) (es : G.Adj p s)
      (er : G.Adj v r) : s ≠ r := by
    intro he
    subst r
    exact r45c_six_no_two_quartics hc (r43c_ordinary_clean_le_two G hc hS)
      dp dv hs hpv es er
  have hxa := hcross x a hx6 epx eva
  have hxb := hcross x b hx6 epx evb
  have hta := hcross t a ht6 ept eva
  have htb := hcross t b ht6 ept evb
  have hap : a ≠ p := by intro h; rw [h,dp] at ha6; omega
  have hbp : b ≠ p := by intro h; rw [h,dp] at hb6; omega
  let R : FourSixRoot G x p := ⟨epx.symm,hx6,dp⟩
  have hZ := r46c_H_forces_two_clean G hc hS dp hpf
  obtain ⟨z,u,hzu,hZeq⟩ := card_eq_two.mp hZ
  have hz : z ∈ ActualClean G := by rw [hZeq]; simp
  have hu : u ∈ ActualClean G := by rw [hZeq]; simp
  have hz7 := (mem_filter.mp hz).2.1
  have hu7 := (mem_filter.mp hu).2.1
  have hzP : z ≠ p := by intro h; rw [h,dp] at hz7; omega
  have huP : u ≠ p := by intro h; rw [h,dp] at hu7; omega
  have exz := r47c_H_pool_complete G hc hS dp hx6 epx hpf z (mem_union_right _ hz)
  have exu := r47c_H_pool_complete G hc hS dp hx6 epx hpf u (mem_union_right _ hu)
  have eaz := r47c_H_pool_complete G hc hS dv ha6 eva hvf z (mem_union_right _ hz)
  have eau := r47c_H_pool_complete G hc hS dv ha6 eva hvf u (mem_union_right _ hu)
  have ebz := r47c_H_pool_complete G hc hS dv hb6 evb hvf z (mem_union_right _ hz)
  have ebu := r47c_H_pool_complete G hc hS dv hb6 evb hvf u (mem_union_right _ hu)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (fullNeighbours G p).card by omega)
  obtain ⟨epw,hw7⟩ := (mem_fullNeighbours G p w).1 hw
  have etw := r47c_H_pool_complete G hc hS dp ht6 ept hpf w (mem_union_left _ hw)
  have hxw : x ≠ w := by intro h; rw [← h,hx6] at hw7; omega
  let l := (fanRoot_adj_of_ne ept.symm hxt.symm ept.ne.symm).symm
  let f := (fanRoot_adj_of_ne epw.symm hxw.symm epw.ne.symm).symm
  let g := fanRoot_adj_of_ne etw.symm hxw.symm epw.ne.symm
  obtain ⟨φ,c,hcR,hac,hbc⟩ := R.r48c_H_two_present hc ht6 hxt.symm hw7 hxw
    ha6 hxa.symm hap hta.symm hb6 hxb.symm hbp htb.symm l f g
  exact R.r48c_H_no_two_present hc ha6 hb6 hxa.symm hxb.symm hap hbp hab hzP.symm huP.symm hzu
    φ hcR (fanRoot_adj_of_ne exz.symm (by intro h; rw [h,hx6] at hz7; omega) hzP).symm
    (fanRoot_adj_of_ne exu.symm (by intro h; rw [h,hx6] at hu7; omega) huP).symm
    (fanRoot_adj_of_ne eaz.symm (by intro h; rw [h,hx6] at hz7; omega) hzP)
    (fanRoot_adj_of_ne ebz.symm (by intro h; rw [h,hx6] at hz7; omega) hzP)
    (fanRoot_adj_of_ne eau.symm (by intro h; rw [h,hx6] at hu7; omega) huP)
    (fanRoot_adj_of_ne ebu.symm (by intro h; rw [h,hx6] at hu7; omega) huP)
    hac hbc

theorem r48c_H_unique_quartic (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) (hH : (TwoSixQuartics G).Nonempty) :
    (degreeClass G 4).card = 1 := by
  obtain ⟨_,he⟩ := r46c_no_five_H_terminal G hc hS hF hH
  have hn := card_pos.mpr hH
  have hm := r48c_H_unique G hc hS
  rw [he] at hn hm
  omega

end Main7A2
#print axioms Main7A2.r48c_H_unique
#print axioms Main7A2.r48c_H_unique_quartic
