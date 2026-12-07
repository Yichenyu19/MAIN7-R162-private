import Main7A2.R28CKiteOrbitCertificate
import Main7A2.R28CKitePhysicalGoal

open Main7 Main7.ProperEdgeColouring
namespace Main7A2.KiteOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y c u t z : V}

/-- No actual kite table with equal terminal stars exists. The only
finite input is the checked 47-row root-swap rank certificate. -/
theorem Frame.impossible (F : Frame G x y c u t z)
    (hG : ¬ HasKColouring G 7) {β : C}
    (T : AuditBetaPath.BetaTable G x y β)
    (hg : F.W.selected T.col = F.L.selected T.col)
    (hh : F.W.other T.col = F.L.other T.col)
    (hfull : ∀ q, ¬ T.col.Missing c q) : False := by
  let X : Set State := {S | F.Real S}
  have hX : X = ∅ := no_bad_family X
    (fun S h => F.real_valid S h) (fun S h => F.real_no_goal hG S h)
    (fun S h p => F.real_rename S h p) (fun S h q hq => F.real_step hG S h q hq)
  have hm : F.state T ∈ X := ⟨β,T,hg,hh,hfull,rfl⟩
  rw [hX] at hm
  exact hm

end Main7A2.KiteOrbit
#print axioms Main7A2.KiteOrbit.Frame.impossible
