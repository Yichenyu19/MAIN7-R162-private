import Main7A2.AuditR82R66RetainedRows
import Main7.DeliveryBridgeD5
import Main7.CriticalFlowDescent

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The external density input is stated on the nonisolated
carrier of each actual edge-minimal kernel, not its ambient type. -/
def KernelDensity (V : Type*) [Fintype V] : Prop :=
  ∀ (F : SimpleGraph V) [Fintype F.support]
    [DecidableRel (F.induce F.support).Adj],
    SixCritical (F.induce F.support) →
    3 ≤ 2 * edgeCount (F.induce F.support) - 5 * vertexCount (V := F.support)

/-- All isolated vertices are removed before invoking density. -/
theorem kernel_support_density (density : KernelDensity V)
    (hcap : ∀ v, H.degree v ≤ 6)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6) :
    3 ≤ inducedExcess F 5 (supportVertices F) := by
  classical
  letI : Fintype F.support := Fintype.ofFinite _
  letI : DecidableRel (F.induce F.support).Adj := Classical.decRel _
  have hcapF (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH).trans (hcap v)
  have hd := density F (hF.sixCritical_induce_support hcapF)
  rw [inducedExcess_support_eq_induce_univ, inducedExcess_univ_eq_twice_edges_sub]
  exact hd

/-- A genuine six-kernel contains a full vertex of the host. -/
theorem kernel_full_survives (hcap : ∀ v, H.degree v ≤ 6)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6) :
    ∃ v ∈ Q H, v ∈ supportVertices F := by
  obtain ⟨v,hv,w,e⟩ := hF.has_nonisolated_full_vertex
    (fun v => (SimpleGraph.degree_le_of_le hFH).trans (hcap v))
  have hl : F.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hFH
  have hu := hcap v
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_supportVertices.mpr e.left_mem_support⟩

/-- Use the actual decidable adjacency instances at both graphs. -/
theorem induced_mono {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (U : Finset V) :
    inducedExcess F 5 U ≤ inducedExcess H 5 U := by
  unfold inducedExcess
  apply sum_le_sum
  intro v _
  apply sub_le_sub_right
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
  exact_mod_cast card_le_card (show U.filter (F.Adj v) ⊆ U.filter (H.Adj v) from
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hFH (mem_filter.mp hw).2⟩)

theorem induced_strict {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F < H) : inducedExcess F 5 univ < inducedExcess H 5 univ := by
  classical
  have hback : ¬ H ≤ F := not_le_of_gt hFH
  obtain ⟨v,w,he,hn⟩ : ∃ v w, H.Adj v w ∧ ¬ F.Adj v w := by
    change ¬ (∀ ⦃v w : V⦄, H.Adj v w → F.Adj v w) at hback
    push Not at hback
    exact hback
  unfold inducedExcess
  simp only [neighboursIn_univ]
  apply sum_lt_sum
  · intro a _
    have h : F.degree a ≤ H.degree a := SimpleGraph.degree_le_of_le hFH.le
    omega
  · refine ⟨v,mem_univ _,?_⟩
    have hsub : F.neighborFinset v ⊂ H.neighborFinset v := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun a ha => (H.mem_neighborFinset v a).2 (hFH.le ((F.mem_neighborFinset v a).1 ha)),?_⟩
      intro h
      exact hn ((F.mem_neighborFinset v w).1 (h.symm ▸ (H.mem_neighborFinset v w).2 he))
    have hh := card_lt_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at hh
    omega

/-- The strict half of Appendix N, now connected to actual
six-critical subgraphs. Only the external density theorem remains
an explicit mathematical hypothesis. -/
theorem colourable_below_three (density : KernelDensity V)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hex : inducedExcess H 5 univ < 3) : HasKColouring H 6 := by
  classical
  by_contra hn
  obtain ⟨F,hFH,hF⟩ := exists_edgeMinimalObstruction hn
  letI : DecidableRel F.Adj := Classical.decRel _
  have hd := kernel_support_density H density hcap hFH hF
  have hm := induced_mono H hFH (supportVertices F)
  have hu := induced_le H hC (supportVertices F)
  omega

/-- The equality half of Appendix N in actual graph terms:
every edge-minimal six-obstruction is the whole host. -/
theorem kernel_eq_host (density : KernelDensity V)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hex : inducedExcess H 5 univ ≤ 3)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6) : F = H := by
  classical
  let U := supportVertices F
  let W := univ \ U
  have hW : univ \ W = U := by ext v; simp [W]
  have hd : 3 ≤ inducedExcess F 5 U := kernel_support_density H density hcap hFH hF
  have hm := induced_mono H hFH U
  have hcut := inducedExcess_sdiff H 5 W
  rw [hW] at hcut
  have hn := cut_nonneg H hC W
  have hz : cutPayment H 5 W = 0 := by omega
  obtain ⟨v,hv,hu⟩ := kernel_full_survives H hcap hFH hF
  have hkeep : ∃ v ∈ Q H, v ∉ W := ⟨v,hv,fun hw => (mem_sdiff.mp hw).2 hu⟩
  have hdis := full_core_survives H hC hconn hz hkeep
  have hWe : W = ∅ := by
    by_contra hne
    have hp := strict_cut H W hdis hstrict (nonempty_iff_ne_empty.mpr hne)
    omega
  have hU : U = univ := by rw [← hW,hWe]; simp
  rw [hU] at hd
  by_contra hne
  have hlt := induced_strict H (lt_of_le_of_ne hFH hne)
  omega

/-- If the host is not six-colourable, it is itself edge-minimal
under the equality hypotheses. No extra carrier premise is needed. -/
theorem colourable_or_critical (density : KernelDensity V)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hex : inducedExcess H 5 univ ≤ 3) :
    HasKColouring H 6 ∨ EdgeMinimalObstruction H 6 := by
  classical
  by_cases h : HasKColouring H 6
  · exact .inl h
  · obtain ⟨F,hFH,hF⟩ := exists_edgeMinimalObstruction h
    letI : DecidableRel F.Adj := Classical.decRel _
    exact .inr (kernel_eq_host H density hcap hC hconn hstrict hex hFH hF ▸ hF)

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.kernel_support_density
#print axioms Main7A2.SixSupport.kernel_full_survives
#print axioms Main7A2.SixSupport.colourable_below_three
#print axioms Main7A2.SixSupport.kernel_eq_host
#print axioms Main7A2.SixSupport.colourable_or_critical
