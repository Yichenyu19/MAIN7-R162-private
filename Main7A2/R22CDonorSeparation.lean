import Main7A2.R21BOrbit32Closed
import Main7A2.R21COrbit42Closed
import Main7A2.R22COrbit52Closed
import Main7A2.NearOrbitGateway

open Main7 Finset Main7A2.AuditSpecial
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- All three distinct low-endpoint cases are discharged by ordinary
kernel-checked certificates. No local finite-orbit contract remains. -/
theorem r22c_donor_no_C (hc : SevenCritical G)
    {d y : V} (hd : d ∈ donorSet G) (edy : G.Adj d y) : y ∉ clmzC G :=
  donor_no_C_of_certificates hc r21b_noOrbit_distinct_3_2
    r21c_noOrbit_distinct_4_2 r22c_noOrbit_distinct_5_2 hd edy

theorem r22c_donor_special_separation (hc : SevenCritical G) :
    DonorSpecialSeparation G :=
  donor_special_separation_of_certificates hc r21b_noOrbit_distinct_3_2
    r21c_noOrbit_distinct_4_2 r22c_noOrbit_distinct_5_2

end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_donor_no_C
#print axioms Main7A2.NearOrbit.r22c_donor_special_separation
