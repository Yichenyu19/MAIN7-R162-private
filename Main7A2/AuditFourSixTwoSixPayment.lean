import Main7A2.AuditFourSixPrivate
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FourSixRoot
variable {x y : V} (R : FourSixRoot G x y)
include R

/-- A true fan move handles the one remaining common support. -/
theorem two_six_all_private (hc : SevenCritical G)
    {s w : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hsw : s ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w) :
    lowHits G w = {y} := by
  classical
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hc' : c ∈ commonPresent φ := by rw [hcR]; simp
  by_cases hf : φ.colour f ≠ c
  · exact R.two_six_retained_private hc hs hsx hxw φ hc' l f hf
  have hfc : φ.colour f = c := not_ne_iff.mp hf
  have hl : φ.colour l ≠ c := fun h => φ.proper l f hsw (h.trans hfc.symm)
  have hsc := R.retained_six_missing hc hs hsx φ hc' l hl
  have hmx : φ.Missing x (φ.colour l) := (R.coverage hc φ hc' hl).resolve_right (fun h => h l rfl)
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have l' : (FanRoot G y x).Adj y s := hrev ▸ l
  have hmcol : ρ.colour l' = φ.colour l := rfl
  have hm' : ρ.Missing x (ρ.colour l') := by
    intro v ed he
    exact hmx ((le_of_eq hrev.symm) ed) (he.trans hmcol)
  obtain ⟨ψ,hm,hfill⟩ := ρ.exists_fanMove R.edge.symm l' hm'
  have hrev' : FanRoot G y s = FanRoot G s y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := s)]
  let χ : ProperEdgeColouring (FanRoot G s y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  have lnew : (FanRoot G s y).Adj y x := hrev' ▸
    (fanRoot_spoke_iff.mpr ⟨R.edge.symm,hsx.symm⟩ : (FanRoot G y s).Adj y x)
  have fnew : (FanRoot G s y).Adj y w :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1.symm hsw.symm f.ne.symm).symm
  have hcol : χ.colour fnew = c :=
    (hm.colour_kept (hrev ▸ f) (hrev'.symm ▸ fnew)).trans hfc
  have hρc : ρ.Missing s c := fun _ ed he => hsc ((le_of_eq hrev.symm) ed) he
  have hχc : χ.Missing s c := fun _ ed he => (hm.missing_away l.ne.symm hsx hρc)
    ((le_of_eq hrev'.symm) ed) he
  let R' : FourSixRoot G s y := ⟨(fanRoot_adj_iff.mp l).1.symm,hs,R.dy⟩
  obtain ⟨d,hd⟩ := R'.common_singleton hc χ
  have hd' : d ∈ commonPresent χ := by rw [hd]; simp
  have hfd : χ.colour fnew ≠ d := by
    rw [hcol]
    intro h
    exact (mem_filter.mp hd').2.1 (h ▸ hχc)
  exact R'.two_six_retained_private hc R.dx hsx.symm hsw χ hd' lnew fnew hfd

/-- Both full supports of a quartic with two six neighbours
are private even when there are degree-five vertices elsewhere. -/
theorem two_six_full_private (hc : SevenCritical G)
    {s : V} (hs : G.degree s = 6) (hsx : s ≠ x) (eys : G.Adj y s) :
    ∀ w ∈ fullNeighbours G y, lowHits G w = {y} := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  intro w hw
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hxw : x ≠ w := by intro h; have hx := R.dx; rw [h,hw7] at hx; omega
  have hsw : s ≠ w := by intro h; rw [h,hw7] at hs; omega
  have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  exact R.two_six_all_private hc hs hsx hxw hsw φ l f

theorem full_count_ge_two (hc : SevenCritical G) :
    2 ≤ (fullNeighbours G y).card := by
  classical
  have hval := hc.vizing_adjacency R.edge.symm
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  change 8 ≤ G.degree x + F.card at hval
  have hsub : F ⊆ fullNeighbours G y := by
    intro w hw
    obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
  have h := card_le_card hsub
  have hx := R.dx
  omega

end FourSixRoot

theorem four_charge_of_two_private (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4) (F : Finset V)
    (hF : F ⊆ fullNeighbours G y)
    (hpriv : ∀ w ∈ F, lowHits G w = {y}) (hcnt : 2 ≤ F.card) :
    0 ≤ clmzCharge G y := by
  classical
  have hnet : ∀ w ∈ F, (1:ℚ) ≤ clmzNet G y w := by
    intro w hw
    obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 (hF hw)
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree y ≤ 4),
      full_low_payment G hc hw7 eyw.symm (.inl hy),sub_zero,hpriv w hw,card_singleton]
    norm_num
  have hother : ∀ w, 0 ≤ clmzNet G y w := by
    intro w
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree y ≤ 4),sub_zero]
    exact clmzSend_nonneg G w y
  have h := clmzCharge_lower_disjoint G y F ∅ (by simp) 1 0 hnet (by simp)
    (fun w _ => hother w)
  rw [hy] at h
  norm_num at h
  have hcnt' : (2:ℚ) ≤ F.card := by exact_mod_cast hcnt
  linarith

/-- Complete two-six quartic charge, no restriction on other vertices. -/
theorem four_two_six_nonneg (hc : SevenCritical G)
    {x y s : V} (R : FourSixRoot G x y) (hs : G.degree s = 6)
    (hsx : s ≠ x) (eys : G.Adj y s) : 0 ≤ clmzCharge G y :=
  four_charge_of_two_private hc R.dy (fullNeighbours G y) (subset_refl _)
    (R.two_six_full_private hc hs hsx eys) (R.full_count_ge_two hc)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FourSixRoot.two_six_all_private
#print axioms Main7A2.AuditSpecial.FourSixRoot.two_six_full_private
#print axioms Main7A2.AuditSpecial.FourSixRoot.full_count_ge_two
#print axioms Main7A2.AuditSpecial.four_charge_of_two_private
#print axioms Main7A2.AuditSpecial.four_two_six_nonneg
