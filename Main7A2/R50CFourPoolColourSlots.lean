import Main7A2.R50CFourPoolLower
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def ColourNeighbours {P : SimpleGraph V} (φ : ProperEdgeColouring P 7) (v : V) (c : Fin 7) : Finset V :=
  univ.filter (fun w => ∃ e : P.Adj v w, φ.colour e = c)

theorem r50c_colour_neighbours_card {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (v : V) (c : Fin 7) :
    (ColourNeighbours φ v c).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨_,e,he⟩ := mem_filter.mp ha
  obtain ⟨_,f,hf⟩ := mem_filter.mp hb
  by_contra hn
  exact φ.proper e f hn (he.trans hf.symm)

/-- Every noncommon cubic leg forces all its pool neighbours onto
one of two common-colour slots, one at the six root and one at
the cubic support itself. -/
theorem r50c_noncommon_pool_cover (hc : SevenCritical G)
    {s p w z : V} (R : FourSixRoot G s p)
    (hw : G.degree w = 7) (hz : G.degree z = 3)
    {U : Finset V} (hU : ∀ u ∈ U, G.degree u = 7 ∧ G.Adj s u)
    (φ : ProperEdgeColouring (FanRoot G s p) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (j : (FanRoot G s p).Adj w z) (hj : φ.colour j ≠ c) :
    U.filter (G.Adj w) ⊆ ColourNeighbours φ s c ∪ ColourNeighbours φ w c := by
  classical
  intro u hu
  obtain ⟨huU,ewu⟩ := mem_filter.mp hu
  obtain ⟨hu7,esu⟩ := hU u huU
  have hpu : p ≠ u := by intro h; rw [← h,R.dy] at hu7; omega
  have hsw : s ≠ w := by intro h; rw [← h,R.dx] at hw; omega
  have hpw : p ≠ w := by intro h; rw [← h,R.dy] at hw; omega
  have hsz : s ≠ z := by intro h; rw [← h,R.dx] at hz; omega
  have hpz : p ≠ z := by intro h; rw [← h,R.dy] at hz; omega
  have huz : u ≠ z := by intro h; rw [h,hz] at hu7; omega
  let f := (fanRoot_adj_of_ne esu.symm esu.ne.symm hpu.symm).symm
  let g := fanRoot_adj_of_ne ewu.symm esu.ne.symm hpu.symm
  by_cases hf : φ.colour f = c
  · apply mem_union_left _
    simp only [ColourNeighbours,mem_filter,mem_univ,true_and]
    exact ⟨f,hf⟩
  · by_cases hg : φ.colour g = c
    · apply mem_union_right _
      simp only [ColourNeighbours,mem_filter,mem_univ,true_and]
      exact ⟨g.symm,(φ.symmetric g.symm).trans hg⟩
    · exact False.elim (hj (R.r50c_cubic_path_leg_common hc hpu hsw hpw hsz hpz huz hz φ hcR f g j hf hg))

end Main7A2
#print axioms Main7A2.r50c_colour_neighbours_card
#print axioms Main7A2.r50c_noncommon_pool_cover
