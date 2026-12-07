import Main7A2.Lean0R159TwoPrivateReceiver
import Main7A2.AuditR93SharedMarkActual

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean0R147
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R160
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A unique five owner with a six-neighbour and exactly two private
receivers cannot have two cubic owners. The marked row uses the
same private-five receiver whose six full slots would be exhausted. -/
theorem cubic_at_most_one (hc : SevenCritical G) (hS : defectSum G≤2)
    (x s : V) (dx : G.degree x=5) (ds : G.degree s=6) (e : G.Adj s x)
    (hfive : ∀ v,G.degree v=5→v=x)
    (hz : (ActualClean G).card=0)
    (hp : (ActualFiveReceivers G).card=1)
    (hn : (PrivateQuarticSupports G).card=1) :
    (degreeClass G 3).card≤1 := by
  classical
  obtain ⟨hg,_,_,hsat⟩ := Main7A2.Lean0R159.two_private_receiver_structure hc hS hz hp hn
  by_contra h
  have hg2 : (degreeClass G 3).card=2 := by omega
  have hA := singleton_five_set dx hfive
  have hm : s∈MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G s 6).2 ds,x,dx,e⟩
  have ha : neighboursIn G (FiveVertices G) s=1 := by
    rw [r35c_neighboursIn_card,hA,filter_singleton,if_pos e,card_singleton]
    norm_num
  have hr := marked_row hc hm
  have hlo : 0≤neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  have hd : 0≤neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have hpos : 0<neighboursIn G (PureFull G) s := by omega
  rw [r35c_neighboursIn_card] at hpos
  obtain ⟨p,hpF⟩ := card_pos.mp (show 0<((PureFull G).filter (G.Adj s)).card by omega)
  obtain ⟨hpPure,esp⟩ := mem_filter.mp hpF
  have hpO : p∈PureOwned G := by
    rw [pure_owned_partition,card_eq_zero.mp hz,empty_union] at hpPure
    exact hpPure
  have hpp := (mem_filter.mp hpO).2
  rw [r35c_neighboursIn_card,hA] at hpp
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(({x}:Finset V).filter (G.Adj p)).card by omega)
  obtain ⟨hvx,epv⟩ := mem_filter.mp hv
  rw [mem_singleton.mp hvx] at epv
  have dp := (mem_degreeClass G p 7).1 (mem_filter.mp (mem_filter.mp hpO).1).1
  have hpL : lowHits G p={x} := by
    apply eq_of_subset_of_card_le
    · intro u hu
      have hu5 := ((mem_lowHits G p u).1 hu).2
      have eu := ((mem_lowHits G p u).1 hu).1
      have hul := (mem_filter.mp (mem_filter.mp hpO).1).2
      by_cases h5 : G.degree u=5
      · exact mem_singleton.mpr (hfive u h5)
      · have hmem : u∈(Low G).filter (G.Adj p) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,eu⟩
        have hcard := card_pos.mpr ⟨u,hmem⟩
        rw [r35c_neighboursIn_card] at hul
        omega
    · have hxL : x∈lowHits G p := (mem_lowHits G p x).2 ⟨epv,by omega⟩
      exact card_le_card (singleton_subset_iff.mpr hxL)
  have hpP : p∈ActualFiveReceivers G := mem_filter.mpr ⟨mem_univ _,dp,x,dx,hpL⟩
  have hpR : p∈R66Receivers G := mem_union_left _ (mem_union_right _ hpP)
  have h6 := hsat hg2 p hpR
  have hsub : (privateCubicSupports G).filter (G.Adj p) ⊆ (degreeClass G 7).filter (G.Adj p) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_degreeClass G v 7).2 (r76_private_cubic_owner (mem_filter.mp hv).1).1,
      (mem_filter.mp hv).2⟩
  have hfull : 6≤neighboursIn G (degreeClass G 7) p := by
    have hcard := card_le_card hsub
    rw [r35c_neighboursIn_card] at h6 ⊢
    omega
  have h5 : 1≤neighboursIn G (FiveVertices G) p := by
    rw [r35c_neighboursIn_card,hA,filter_singleton,if_pos epv,card_singleton]
    norm_num
  have hmark : 1≤neighboursIn G (MarkedSix G) p := by
    rw [r35c_neighboursIn_card]
    have h := card_pos.mpr ⟨s,mem_filter.mpr ⟨hm,esp.symm⟩⟩
    omega
  have hcap := full_row_capacity dp
  omega

end Main7A2.Lean0R160
#print axioms Main7A2.Lean0R160.cubic_at_most_one
