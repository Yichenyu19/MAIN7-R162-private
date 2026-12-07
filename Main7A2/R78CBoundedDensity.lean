import Main7A2.R77CDensityGateway
import Main7A2.CollabDensityInterface
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
universe u

/-- Only the finite-order and full-class range needed by the actual
matching kernels, rather than the complete LMZ theorem. -/
def LMZ18Ten : Prop :=
  ∀ (W : Type u) [Fintype W], Fintype.card W ≤ 18 →
    SmallSixCriticalDensity W 10

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r78c_support_order_le (F : SimpleGraph V) [Fintype F.support] :
    Fintype.card F.support ≤ Fintype.card V :=
  Fintype.card_le_of_injective (Subtype.val : F.support → V) Subtype.val_injective

/-- A six-vertex of a real critical kernel is necessarily a retained
six-vertex of its actual matching host. The full count is thus inherited
from the original seven-class when the host has this degree profile. -/
theorem r78c_kernel_full_count {H F : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel F.Adj]
    [Fintype F.support] [DecidableRel (F.induce F.support).Adj]
    (hFH : F ≤ H) (hcap : ∀ v, H.degree v ≤ 6)
    (hfull : ∀ v, H.degree v=6 → G.degree v=7) :
    (univ.filter (fun v : F.support => (F.induce F.support).degree v=6)).card ≤
      (degreeClass G 7).card := by
  classical
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro v hv
  have h := (mem_filter.mp hv).2
  rw [induce_support_degree_eq] at h
  have hl := SimpleGraph.degree_le_of_le hFH (v := (v : V))
  have hh := hcap v
  exact (mem_degreeClass G (v : V) 7).2 (hfull v (by omega))

theorem r78c_actual_kernel_density (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (density : LMZ18Ten.{u}) {H F : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel F.Adj]
    (hFH : F≤H) (hF : EdgeMinimalObstruction F 6)
    (hcap : ∀ v, H.degree v≤6)
    (hfull : ∀ v, H.degree v=6 → G.degree v=7) :
    3 ≤ inducedExcess F 5 (supportVertices F) := by
  classical
  letI : Fintype F.support := Fintype.ofFinite _
  letI : DecidableRel (F.induce F.support).Adj := Classical.decRel _
  have ⟨hn,hq⟩ := r77c_min_five_density_range hc hS hmin
  have hs := (r78c_support_order_le F).trans hn
  have h6 := (r78c_kernel_full_count (G := G) hFH hcap hfull).trans hq
  have hk := hF.sixCritical_induce_support
    (fun v => (SimpleGraph.degree_le_of_le hFH).trans (hcap v))
  have hd := density F.support hs (F.induce F.support) hk h6
  rw [inducedExcess_support_eq_induce_univ,inducedExcess_univ_eq_twice_edges_sub]
  exact hd

theorem r78c_small_even (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (hn : Fintype.card V≤14)
    (heven : Even (Fintype.card V)) (density : LMZ18Ten.{u}) : False := by
  classical
  obtain ⟨M,hm⟩ := r68c_min_five_even_matching hc hS hmin heven
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨F,hFH,hF⟩ := exists_obstruction_deleteMatching hm.1 hc.no_seven_colour
  letI : DecidableRel F.Adj := Classical.decRel _
  have hcap (v : V) : H.degree v≤6 := by
    have h := degree_deletePerfectMatching hm v
    have h' := hc.max_degree_le v
    change H.degree v+1=G.degree v at h
    omega
  have hfull (v : V) (hv : H.degree v=6) : G.degree v=7 := by
    have h := degree_deletePerfectMatching hm v
    change H.degree v+1=G.degree v at h
    omega
  have hd := r78c_actual_kernel_density hc hS hmin density hFH hF hcap hfull
  exact r70c_small_perfect_kernel_impossible hc hS hmin hm hn hFH hF hd

theorem r78c_large_even (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (h6 : ∀ v, G.degree v≠6)
    (hind : ∀ x y, G.degree x=5 → G.degree y=5 → ¬G.Adj x y)
    (density : LMZ18Ten.{u}) : False := by
  apply r57c_independent_no_six_contradiction hc hS hmin h6 hind
  intro F _
  exact density F.support ((r78c_support_order_le F).trans
    (r77c_min_five_density_range hc hS hmin).1)

end Main7A2
#print axioms Main7A2.r78c_actual_kernel_density
#print axioms Main7A2.r78c_small_even
#print axioms Main7A2.r78c_large_even
