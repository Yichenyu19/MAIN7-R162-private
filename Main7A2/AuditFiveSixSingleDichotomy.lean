import Main7A2.AuditGeneralNearTight

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In one actual single-deletion kernel, a full support retains
every host incidence. For a five-vertex at the end of a surviving
arm, presence of the deleted colour forces host degree at most four. -/
theorem single_good_support_transfer
    {x y w z : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    (hw : F.degree w = 6) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5)
    (g : (FanRoot G x y).Adj w z)
    (hgood : F.Adj w z → 5 ≤ F.degree z) :
    φ.colour g = c ∨ (G.degree z = 5 ∧ φ.Missing z c) := by
  classical
  by_cases hg : φ.colour g = c
  · exact .inl hg
  · let H := φ.rootedRetention (univ.erase c)
    have hH : H.Adj w z := .inl ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩⟩
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hcapw := hcap w
    change H.degree w ≤ 6 at hcapw
    have heq : F.degree w = H.degree w := by omega
    have hF := AuditTight.star_of_degree_eq hFH heq hH
    have h5 := hgood hF
    have hsub := hFH.trans (common_retained_le e φ (univ.erase c))
    have hdeg := SimpleGraph.degree_le_of_le hsub (v := z)
    refine .inr ⟨by omega,?_⟩
    by_contra hn
    obtain ⟨v,ev,hv⟩ := φ.exists_colour_of_not_missing hn
    have hHG := common_retained_le e φ (univ.erase c)
    have hFHz : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
    have hHGz : H.degree z ≤ G.degree z := SimpleGraph.degree_le_of_le hHG
    have hzEq : H.degree z = G.degree z := by omega
    have hret := AuditTight.star_of_degree_eq hHG hzEq (fanRoot_adj_iff.mp ev).1
    rcases hret with ⟨ed,hm⟩ | hr
    · exact (mem_erase.mp hm).1 hv
    · rw [SimpleGraph.edge_adj] at hr
      rcases hr.1 with h | h
      · exact hxz h.1.symm
      · exact hyz h.1.symm

/-- If the single-deletion kernel uses the full root slack, its
actual full neighbours obey the required strong-arm rule. -/
theorem five_six_tight_single_arm
    {x y w z : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hF : EdgeMinimalObstruction F 6)
    (hroot : F.Adj x y) (ht : F.degree x + F.degree y = 8)
    (hy : F.degree y < 6)
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    (f : F.Adj y w) (hw : F.degree w = 6)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5)
    (g : (FanRoot G x y).Adj w z) : φ.colour g = c := by
  classical
  by_contra hn
  let H := φ.rootedRetention (univ.erase c)
  have hH : H.Adj w z := .inl ⟨g,mem_erase.mpr ⟨hn,mem_univ _⟩⟩
  have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
  have hcapw := hcap w
  change H.degree w ≤ 6 at hcapw
  have heq : F.degree w = H.degree w := by omega
  have hgF := AuditTight.star_of_degree_eq hFH heq hH
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hfull := tight_path_full_of_second_nonfull hF.uncolourable hroot
    ht hy hxw hxz hyz f hgF.symm ψ
  have hdeg := SimpleGraph.degree_le_of_le
    (hFH.trans (common_retained_le e φ (univ.erase c))) (v := z)
  omega

/-- The near-tight case is the only residual obstruction inside a
single-colour kernel. In the tight case every full neighbour has
no surviving remote low arm. -/
theorem five_six_single_kernel_dichotomy (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (c : Fin 7) (hc' : c ∈ commonPresent φ) :
    ∃ F ≤ φ.rootedRetention (univ.erase c), EdgeMinimalObstruction F 6 ∧
      F.Adj x y ∧
      2 ≤ ((F.neighborFinset y).filter
        (fun w => F.degree w = 6 ∧ w ≠ x)).card ∧
      ((F.degree x = 5 ∧ F.degree y = 4) ∨
        ∀ w z : V, F.Adj y w → F.degree w = 6 → x ≠ w →
          x ≠ z → y ≠ z → G.degree z ≤ 5 →
          ∀ g : (FanRoot G x y).Adj w z, φ.colour g = c) := by
  classical
  obtain ⟨F,hFH,hF,hroot,hxlo,hxhi,hylo,hyhi,hsum,hcap,hcount⟩ :=
    five_six_single_kernel_capacity hc e hx hy φ c hc'
  refine ⟨F,hFH,hF,hroot,hcount,?_⟩
  by_cases h : F.degree x = 5 ∧ F.degree y = 4
  · exact .inl h
  · right
    intro w z f hw hxw hxz hyz hz g
    exact five_six_tight_single_arm e φ c hFH hF hroot (by omega)
      (by omega) hcap f hw hxw hxz hyz hz g

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.single_good_support_transfer
#print axioms Main7A2.AuditSpecial.five_six_tight_single_arm
#print axioms Main7A2.AuditSpecial.five_six_single_kernel_dichotomy
