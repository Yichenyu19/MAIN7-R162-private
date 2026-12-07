import Main7A2.CollabFourVertexPrivacyClosed
import Main7A2.CollabSixDensityFour
open Main7 Finset
noncomputable section
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem six_density_odd_min_four_unconditional (hc : SixCritical G)
    (hmin : ∀ v, 4 ≤ G.degree v) (hodd : Odd (Fintype.card V)) :
    3 ≤ 2*edgeCount G-5*vertexCount (V := V) :=
  six_density_odd_min_four hc hmin (six_density_four_privacy hc) hodd

theorem six_density_four_residue_unconditional (hc : SixCritical G)
    (hmin : ∀ v, 4 ≤ G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V := V) < 3) :
    Even (Fintype.card V) ∧ inducedExcess G 5 univ=2 ∧
      2 ≤ (degreeVertices G 4).card ∧ (degreeVertices G 4).card≤4 ∧
      (degreeVertices G 6).card=(degreeVertices G 4).card+2 :=
  six_density_four_residue hc hmin (six_density_four_privacy hc) hbad

end Main7A2.Collab
#print axioms Main7A2.Collab.six_density_odd_min_four_unconditional
#print axioms Main7A2.Collab.six_density_four_residue_unconditional
