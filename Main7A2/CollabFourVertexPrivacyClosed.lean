import Main7A2.CollabSixQuarticSaturationClosed
import Main7A2.CollabFourVertexPrivacyCrowd
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Complete construction of the formerly conditional privacy interface. -/
theorem six_density_four_privacy (hc : SixCritical G) :
    SixDensityR5.FourVertexPrivacy G := by
  refine ⟨?_,?_⟩
  · intro a ha hrow q hq
    exact six_density_two_private hc ha hrow hq
  · intro a ha q hq hcrowd p hp hpq
    obtain ⟨eaq,hq6⟩ := (neighboursOfDegree_mem (G:=G) 6 a q).1 hq
    obtain ⟨eap,hp6⟩ := (neighboursOfDegree_mem (G:=G) 6 a p).1 hp
    obtain ⟨s,t,hsa,hta,hst,eqs,eqt,hs4,ht4⟩ :=
      quartic_crowd_two_witnesses (G:=G) ha eaq hq6 hcrowd
    let S : SixQuarticSaturation G q a s t :=
      ⟨eaq.symm,hq6,ha,by omega,by omega,hst,
        fanRoot_spoke_iff.mpr ⟨eqs,hsa⟩,fanRoot_spoke_iff.mpr ⟨eqt,hta⟩⟩
    have hsub : SixDensityR5.neighboursOfDegree G 4 p ⊆ {a} := by
      intro z hz
      obtain ⟨epz,hz4⟩ := (neighboursOfDegree_mem (G:=G) 4 p z).1 hz
      apply mem_singleton.mpr
      by_contra hza
      exact six_quartic_saturated_private hc S eap hp6 hpq epz hza (by omega)
    have hamem : a ∈ SixDensityR5.neighboursOfDegree G 4 p :=
      (neighboursOfDegree_mem (G:=G) 4 p a).2 ⟨eap.symm,ha⟩
    have hle := card_le_card hsub
    have hpos := card_pos.mpr (show (SixDensityR5.neighboursOfDegree G 4 p).Nonempty from ⟨a,hamem⟩)
    simp only [card_singleton] at hle
    omega

end Main7A2.Collab
#print axioms Main7A2.Collab.six_density_four_privacy
