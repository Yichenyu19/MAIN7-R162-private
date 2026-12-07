import Main7A2.R50CFourPoolColourSlots
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def CubicCommonSupports {s p : V} (φ : ProperEdgeColouring (FanRoot G s p) 7) (c : Fin 7) : Finset V :=
  (privateCubicSupports G).filter (fun w => ∃ z ∈ degreeClass G 3, w ∈ ColourNeighbours φ z c)

theorem r50c_cubic_common_card {s p : V}
    (φ : ProperEdgeColouring (FanRoot G s p) 7) (c : Fin 7) :
    (CubicCommonSupports φ c).card ≤ (degreeClass G 3).card := by
  classical
  let E := CubicCommonSupports φ c
  let C := degreeClass G 3
  have h (w : V) (hw : w ∈ E) : ∃ z ∈ C, w ∈ ColourNeighbours φ z c :=
    (mem_filter.mp hw).2
  let pick (w : V) : V := if hw : w ∈ E then (h w hw).choose else w
  have hp (w : V) (hw : w ∈ E) : pick w ∈ C ∧ w ∈ ColourNeighbours φ (pick w) c := by
    simpa only [pick,dif_pos hw] using (h w hw).choose_spec
  have hi : Set.InjOn pick E := by
    intro w hw v hv he
    have hw' := (hp w hw).2
    have hv' := (hp v hv).2
    rw [← he] at hv'
    exact (card_le_one.mp (r50c_colour_neighbours_card φ (pick w) c)) w hw' v hv'
  have hsub : E.image pick ⊆ C := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (hp w hw).1
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hi] at hcard
  exact hcard

theorem r50c_noncommon_cubic_leg (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s p : V} (R : FourSixRoot G s p)
    (φ : ProperEdgeColouring (FanRoot G s p) 7) (c : Fin 7)
    {w : V} (hw : w ∈ privateCubicSupports G \ CubicCommonSupports φ c) :
    ∃ z : V, ∃ j : (FanRoot G s p).Adj w z, G.degree w = 7 ∧ G.degree z = 3 ∧ φ.colour j ≠ c := by
  classical
  obtain ⟨hwL,hwE⟩ := mem_sdiff.mp hw
  obtain ⟨z,hz,ezw,hw7,_⟩ := r50c_private_cubic_owner G hc hS hwL
  have hzs : z ≠ s := by intro h; rw [h,R.dx] at hz; omega
  have hzp : z ≠ p := by intro h; rw [h,R.dy] at hz; omega
  let j := fanRoot_adj_of_ne ezw hzs hzp
  refine ⟨z,j.symm,hw7,hz,?_⟩
  intro hj
  apply hwE
  change w ∈ CubicCommonSupports φ c
  simp only [CubicCommonSupports,mem_filter]
  refine ⟨hwL,z,(mem_degreeClass G z 3).2 hz,?_⟩
  simp only [ColourNeighbours,mem_filter,mem_univ,true_and]
  exact ⟨j,(φ.symmetric j).trans hj⟩

end Main7A2
#print axioms Main7A2.r50c_cubic_common_card
#print axioms Main7A2.r50c_noncommon_cubic_leg
