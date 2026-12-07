import Main7A2.TightPureCContract
import Main7A2.AuditC5PhysicalGateway
open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Exact physical domain of the R17 finite orbit certificate.
z and t may coincide. All other inequalities follow from these
degree bounds and the actual edges, plus the explicit inequalities.
The certificate-to-Lean bridge is not assumed proved by this definition. -/
def NonTightFullLongGate (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y z r s t : V,
    G.degree x = 3 → G.degree y = 7 → G.degree r = 7 → G.degree s = 7 →
    3 ≤ G.degree z → G.degree z ≤ 5 →
    2 ≤ G.degree t → G.degree t ≤ 3 → G.degree z + G.degree t ≤ 7 →
    x ≠ z → x ≠ t → y ≠ s →
    G.Adj x y → G.Adj y z → G.Adj y r → G.Adj r s → G.Adj s t → False

theorem donor_no_C_of_long_gate (hc : SevenCritical G)
    (gate : NonTightFullLongGate G) {d y : V}
    (hd : d ∈ donorSet G) (edy : G.Adj d y) : y ∉ clmzC G := by
  intro hC
  obtain ⟨hy,x,z,hxz,eyx,hx,eyz,hz⟩ := (mem_clmzC G y).1 hC
  obtain ⟨hnT,hnP,a,ha,hda⟩ := (mem_donorSet G d).1 hd
  obtain ⟨t,ht,eta⟩ := (mem_parentSet G a).1 ha
  have h7d := (donor_degree_seven_and_no_low_neighbour hc hd).1
  have h7a := parent_degree G hc ha
  have hxt : x ≠ t := by intro h; rw [h,ht] at hx; omega
  have hya : y ≠ a := by
    intro h
    subst a
    have hL := parent_lowHits_singleton G hc ht eta
    have hm : x ∈ lowHits G y := (mem_lowHits G y x).2 ⟨eyx,by omega⟩
    rw [hL,mem_singleton] at hm
    exact hxt hm
  have hz3 : 3 ≤ G.degree z := by
    have hm := critical_min_degree_two G hc z
    by_contra h
    have h2 : G.degree z = 2 := by omega
    have hL := parent_lowHits_singleton G hc h2 eyz.symm
    have hm' : x ∈ lowHits G y := (mem_lowHits G y x).2 ⟨eyx,by omega⟩
    rw [hL,mem_singleton] at hm'
    exact hxz hm'
  exact gate x y z d a t hx hy h7d h7a hz3 hz (by omega) (by omega) (by omega)
    hxz hxt hya eyx.symm eyz edy.symm hda eta.symm

theorem donor_special_separation_of_long_gate (hc : SevenCritical G)
    (gate : NonTightFullLongGate G) : DonorSpecialSeparation G := by
  intro d hd w e
  exact ⟨donor_no_B hc hd e,donor_no_C_of_long_gate hc gate hd e⟩

/-- The finite long-path contract suffices for both special-centre
separations required by the actual degree-two charge proof. -/
theorem no_degree_two_of_clmz_long_gate (hc : SevenCritical G)
    (gate : NonTightFullLongGate G)
    (hnonneg : ∀ v, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    ∀ x, G.degree x ≠ 2 :=
  no_degree_two_of_clmz G hc (donor_special_separation_of_long_gate hc gate)
    hnonneg hexcess cross kite

namespace AuditSpecial

theorem pure_C_exclusive_of_long_gate (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (gate : NonTightFullLongGate G) : PureCleanCExclusive G := by
  intro r y s hr hL ery ers hyC hsC
  by_contra hys
  obtain ⟨hy,x,z,hxz,eyx,hx,eyz,hz⟩ := (mem_clmzC G y).1 hyC
  obtain ⟨hs,u,v,huv,esu,hu,esv,hv⟩ := (mem_clmzC G s).1 hsC
  have hz3 : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
  have hv3 : G.degree v = 3 := by rcases hd v with h | h | h <;> omega
  have h (t : V) (ht : G.degree t = 3) (est : G.Adj s t) (hxt : x ≠ t) : False :=
    gate x y z r s t hx hy hr hs (by omega) hz (by omega) (by omega) (by omega)
      hxz hxt hys eyx.symm eyz ery.symm ers est
  by_cases he : x = u
  · exact h v hv3 esv (he.trans_ne huv)
  · exact h u hu esu he

theorem pure_edge_bound_of_long_gate (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (gate : NonTightFullLongGate G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_C_exclusive hc hd (pure_C_exclusive_of_long_gate hc hd gate)

end AuditSpecial
end Main7A2

#print axioms Main7A2.donor_no_C_of_long_gate
#print axioms Main7A2.donor_special_separation_of_long_gate
#print axioms Main7A2.no_degree_two_of_clmz_long_gate
#print axioms Main7A2.AuditSpecial.pure_C_exclusive_of_long_gate
#print axioms Main7A2.AuditSpecial.pure_edge_bound_of_long_gate
