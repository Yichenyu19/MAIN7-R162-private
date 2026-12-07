import Main7A2.R54CIndependentHall
import Main7A2.AuditR64SaturatedFiveClosed

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Appendix C, saturated-pair restriction: the two shared saturated
rows have distinct colours from the common palette of the original root.
The root move is physical and leaves the entire other owner's star intact. -/
theorem r55c_two_saturated_stems_common (hc : SevenCritical G)
    {q r x y a b : V} (R : FiveSaturation G q x y a b)
    (S : FiveSaturation G r x y a b)
    (φ : ProperEdgeColouring (FanRoot G q x) 7)
    (f : (FanRoot G q x).Adj x r)
    (hβ : φ.Missing q (φ.colour f))
    (g : (FanRoot G q x).Adj r y) :
    φ.colour R.legA ∈ commonPresent φ ∧
    φ.colour g ∈ commonPresent φ ∧
    φ.colour R.legA ≠ φ.colour g := by
  classical
  obtain ⟨ψ,hkeep,hx,_,_,_,_⟩ := quartic_move_root φ R.edge f hβ
  have hC := S.legA_common hc ψ
  have hcol := hkeep g S.legA
  have hxp : ¬ φ.Missing x (φ.colour g) := by
    intro h
    exact (mem_filter.mp hC).2.2 (hcol.symm ▸ ((hx _).2 h))
  have hrq : r ≠ q := by
    intro h
    subst r
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := x) (b := q))
  have hyx : y ≠ x := (fanRoot_spoke_iff.mp S.legA).2
  have hne : φ.colour g ≠ φ.colour f := by
    intro h
    exact φ.proper g f.symm hyx (h.trans (φ.symmetric f.symm).symm)
  have hqp : ¬ φ.Missing q (φ.colour g) := by
    intro h
    have hm : φ.colour g ∈ φ.retainedMissing univ q := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [R.root_missing_eq φ hβ,mem_singleton] at hm
    exact hne hm
  refine ⟨R.legA_common hc φ,mem_filter.mpr ⟨mem_univ _,hqp,hxp⟩,?_⟩
  intro h
  exact φ.proper R.legA.symm g.symm hrq.symm
    ((φ.symmetric R.legA.symm).trans (h.trans (φ.symmetric g.symm).symm))

/-- Four common five-owners at a full support give an actual saturated
star, with no selected or abstract edge labels. -/
def r55c_saturation_of_four {q x y a b : V}
    (hq : G.degree q = 7) (hx : G.degree x = 5)
    (hy : G.degree y = 5) (ha : G.degree a = 5) (hb : G.degree b = 5)
    (ex : G.Adj q x) (ey : G.Adj q y) (ea : G.Adj q a) (eb : G.Adj q b)
    (hyx : y ≠ x) (hax : a ≠ x) (hbx : b ≠ x)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    FiveSaturation G q x y a b :=
  ⟨ex,hq,hx,hy.le,ha.le,hb.le,hya,hyb,hab,
    fanRoot_spoke_iff.mpr ⟨ey,hyx⟩,
    fanRoot_spoke_iff.mpr ⟨ea,hax⟩,
    fanRoot_spoke_iff.mpr ⟨eb,hbx⟩⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r55c_two_saturated_stems_common
#print axioms Main7A2.AuditSpecial.r55c_saturation_of_four
