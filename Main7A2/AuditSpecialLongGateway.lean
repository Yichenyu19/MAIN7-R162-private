import Main7A2.AuditSpecialQuarticDonors
import Main7A2.TightRootFullPath

open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R15 discharges the full-degree half of the R36 B-local contract. -/
theorem B_clean_donor_other_full (hc : SevenCritical G)
    {x y w q : V} (hx : G.degree x = 3) (hy : G.degree y = 6)
    (hxy : G.Adj x y) (hw : G.degree w = 7)
    (hL : (lowHits G w).card = 0)
    (eyw : G.Adj y w) (ewq : G.Adj w q) (hqy : q ≠ y) :
    G.degree q = 7 := by
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxq : x ≠ q := by
    intro h
    subst q
    have hmem : x ∈ lowHits G w := (mem_lowHits G w x).2 ⟨ewq,by omega⟩
    have hp := card_pos.mpr (show (lowHits G w).Nonempty from ⟨x,hmem⟩)
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  exact tight_path_full_of_second_nonfull hc.no_seven_colour hxy
    (by omega) (by omega) hxw hxq hqy.symm eyw ewq.symm φ

/-- Only the genuine long-path cleanliness assertion remains. -/
def PureBLong (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y w q : V, G.degree x = 3 → G.degree y = 6 → G.Adj x y →
    G.degree w = 7 → (lowHits G w).card = 0 → G.Adj y w →
    G.Adj w q → q ≠ y → ¬ G.Adj x q → (lowHits G q).card = 0

theorem pure_B_local_of_long (hc : SevenCritical G)
    (hlong : PureBLong G) : PureBLocal G := by
  intro x y w q hx hy e hw hL eyw ewq hqy
  exact ⟨B_clean_donor_other_full hc hx hy e hw hL eyw ewq hqy,
    hlong x y w q hx hy e hw hL eyw ewq hqy⟩

/-- Shared R15/R37 interface. The four-point full-degree assertion
is no longer an assumption of the pure-domain edge bound. -/
theorem pure_edge_bound_of_long (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hlong : PureBLong G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_local hc hd hex (pure_B_local_of_long hc hlong)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.B_clean_donor_other_full
#print axioms Main7A2.AuditSpecial.pure_B_local_of_long
#print axioms Main7A2.AuditSpecial.pure_edge_bound_of_long
