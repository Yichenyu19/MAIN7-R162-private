import Main7A2.Lean0R147FullHighProfile
import Main7A2.Lean0R144FullHighEntrance

open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean0R147
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All full-high singleton cases except the physical zero-six
three-quartic profile are now excluded using the compiled terminal. -/
theorem singleton_full_high_only_residual (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (x : V) (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q = 7) :
    (degreeClass G 4).card=3 ∧ (degreeClass G 6).card=0 := by
  classical
  obtain ⟨hZ,hmin,hP,hPN,hb,hk,hkp,hi⟩ := singleton_full_high_profile hc hS x hx hfive hxfull
  have hn1 := singleton_full_high_k_ne_one hc hS x hx hfive hxfull
  let k := (degreeClass G 4).card
  let w := (degreeClass G 6).card
  let P := (ActualFiveReceivers G).card
  change 1≤k at hk
  change k+P≤3 at hkp
  change k≠1 at hn1
  have hk23 : k=2 ∨ k=3 := by omega
  have hlo := Main7A2.Lean0R146.six_incidence_lower hc hS hmin
    (fun a ha q e => hxfull q (hfive a ha ▸ e))
  have hup := Main7A2.Lean0R146.full_high_incidence_upper hc hS hmin x hx hfive hxfull hZ
  change 2*(w:ℤ) ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) ∧
    (w:ℤ)*(7-(w:ℤ)) ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) at hlo
  change edgesBetween G (degreeClass G 6) (degreeClass G 7) ≤ 2*(k:ℤ)+4+(P:ℤ) at hup
  have hbudget : 2*(w:ℤ)≤(k:ℤ)+7 := by omega
  have hcross : (w:ℤ)*(7-(w:ℤ))≤(k:ℤ)+7 := by
    calc
      _ ≤ edgesBetween G (degreeClass G 6) (degreeClass G 7) := hlo.2
      _ ≤ 2*(k:ℤ)+4+(P:ℤ) := hup
      _ ≤ (k:ℤ)+7 := by omega
  by_contra hn
  have hpos : k=3 → 0<w := by
    intro h
    by_contra hw
    exact hn ⟨h,by omega⟩
  exact Main7A2.Lean0R144.single_full_high_impossible hc hS hmin x hx hfive hxfull
    hk23 hpos (by simpa [mul_comm] using hbudget) hcross

end Main7A2.Lean0R147
#print axioms Main7A2.Lean0R147.singleton_full_high_only_residual
