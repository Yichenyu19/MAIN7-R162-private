import Main7A2.R85CTwoTwoClosed
import Main7A2.CollabOneTwoClosed
import Main7A2.CollabMinFourNoFiveClosed
import Main7A2.R78CMainGateway
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupDensity
open SixDensityLocal Collab AuditSpecial
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact remaining minimum-four profiles after merging both collaborators. -/
theorem min_four_profiles (hc : SixCritical G)
    (hmin : ∀ v, 4 ≤ G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    (degreeClass G 5).card=2 ∧
    (((degreeClass G 4).card=2 ∧ (degreeClass G 6).card=4 ∧ Fintype.card V=8) ∨
     ((degreeClass G 4).card=3 ∧ (degreeClass G 6).card=5 ∧ Fintype.card V=10)) := by
  obtain ⟨hev,_,hl,_,hq⟩ := six_density_four_residue_unconditional hc hmin (by omega)
  obtain ⟨h4,h5,_⟩ := min_four_remaining_fives_le_two hc hmin hbad
  change 2≤(degreeClass G 4).card at hl
  change (degreeClass G 6).card=(degreeClass G 4).card+2 at hq
  have hzero (d : ℕ) (hd : d<4) : (degreeClass G d).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (mem_degreeClass G v d).1 hv
    have := hmin v
    omega
  have h2 := hzero 2 (by decide)
  have h3 := hzero 3 (by decide)
  have ho := order_layers hc
  obtain ⟨k,hk⟩ := hev
  have h5ne : (degreeClass G 5).card≠0 := by
    intro h
    by_cases ha : (degreeClass G 4).card=2
    · exact min_four_two_quartics_no_fives hc hmin h ha (by omega)
    · exact min_four_three_quartics_no_fives hc hmin h (by omega) (by omega)
  exact ⟨by omega,by omega⟩

/-- All density failures with at least one degree-two vertex are excluded. -/
theorem bad_density_no_two (hc : SixCritical G)
    (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    (degreeClass G 2).card=0 := by
  have h := two_population_final hc hQ
  by_contra hn
  by_cases h1 : (degreeClass G 2).card=1
  · exact one_two_impossible hc h1 hQ hbad
  · have hh := two_two_density hc (by omega) hQ
    omega

/-- Remaining mathematical inputs: degree-three hosts, or the two exact
minimum-four profiles. No assertion that those inputs have been proved. -/
def CubicResidual : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], SixCritical H →
    Fintype.card W≤18 → (degreeClass H 6).card≤10 →
    (degreeClass H 2).card=0 → 0<(degreeClass H 3).card →
    2*edgeCount H-5*vertexCount (V := W)≤2 → False

def MinFourResidual : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], SixCritical H →
    (∀ v, 4≤H.degree v) →
    (degreeClass H 5).card=2 →
    (((degreeClass H 4).card=2 ∧ (degreeClass H 6).card=4 ∧ Fintype.card W=8) ∨
     ((degreeClass H 4).card=3 ∧ (degreeClass H 6).card=5 ∧ Fintype.card W=10)) → False

theorem density_of_residuals (cubic : CubicResidual.{u})
    (four : MinFourResidual.{u}) : LMZ18Ten.{u} := by
  apply r79c_residual_implies_bounded
  intro W _ _ H _ hc hn hq _ _ _ hb
  have h2 := bad_density_no_two hc hq hb
  by_cases h3 : 0<(degreeClass H 3).card
  · exact cubic W H hc hn hq h2 h3 hb
  · have hmin (v : W) : 4≤H.degree v := by
      have h := min_degree_two hc v
      by_contra hv
      have hd : H.degree v=2 ∨ H.degree v=3 := by omega
      rcases hd with hd|hd
      · have hp := card_pos.mpr (show (degreeClass H 2).Nonempty from
          ⟨v,(mem_degreeClass H v 2).2 hd⟩)
        omega
      · exact h3 (card_pos.mpr ⟨v,(mem_degreeClass H v 3).2 hd⟩)
    obtain ⟨h5,hp⟩ := min_four_profiles hc hmin hb
    exact four W H hc hmin h5 hp

theorem main7_of_residuals (hc : SevenCritical G)
    (cubic : CubicResidual.{u}) (four : MinFourResidual.{u})
    (mixed : defectSum G=2 → (FiveVertices G).Nonempty →
      ((degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty) → False) :
    3*vertexCount (V := V)+2≤edgeCount G :=
  r78c_main7_of_bounded_density_and_mixed hc (density_of_residuals cubic four) mixed
end Main7A2.CrossGroupDensity
#print axioms Main7A2.CrossGroupDensity.min_four_profiles
#print axioms Main7A2.CrossGroupDensity.bad_density_no_two
#print axioms Main7A2.CrossGroupDensity.density_of_residuals
#print axioms Main7A2.CrossGroupDensity.main7_of_residuals
