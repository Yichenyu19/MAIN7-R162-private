import Main7A2.R49CFSharedIndependent
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The one-common-colour version of the full-root triangle cut.
It is an internal theorem for an actual six-colour obstruction,
not an invocation of Sanders--Zhao. -/
theorem r49c_six_cubic_triangle (hG : EdgeMinimalObstruction G 6)
    {x y z u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 3)
    (hyz : y ≠ z) (hyu : y ≠ u) (hz : G.degree z ≤ 3)
    (exz : G.Adj x z) (exu : G.Adj x u) (euz : G.Adj u z) : False := by
  classical
  obtain ⟨φ⟩ := hG.colour_delete_edge e
  obtain ⟨c,hc⟩ := near_common_unique hG.uncolourable e (by omega) φ
  have hcR : c ∈ commonPresent φ := by rw [hc]; simp
  let K := (univ : Finset (Fin 6)).erase c
  let H := φ.rootedRetention K
  let f := (fanRoot_adj_of_ne exz.symm exz.ne.symm hyz.symm).symm
  let g := (fanRoot_adj_of_ne exu.symm exu.ne.symm hyu.symm).symm
  let j := fanRoot_adj_of_ne euz exu.ne.symm hyu.symm
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    near_tight_kernel hG.uncolourable e (by omega) (by omega) (by omega)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hxF : F.degree x = 5 := by omega
  have hyF : F.degree y = 2 := by omega
  change EdgeMinimalObstruction F 5 at hF
  change F ≤ H at hFH
  change ∀ v, H.degree v ≤ 5 at hcap
  have hfcap (v : V) : F.degree v ≤ 5 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  have hFG := hFH.trans (retained_le e φ K)
  have hzF : F.degree z ≤ 3 := (SimpleGraph.degree_le_of_le hFG).trans hz
  have full_edge {a b : V} (ha : F.degree a = 5) (ed : (FanRoot G x y).Adj a b)
      (hn : φ.colour ed ≠ c) : F.Adj a b := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := a)
    have h2 := hcap a
    have he : F.degree a = H.degree a := by omega
    exact AuditTight.star_of_degree_eq hFH he (.inl ⟨ed,mem_erase.mpr ⟨hn,mem_univ _⟩⟩)
  have hf : φ.colour f = c := by
    by_contra hn
    have hh := AuditTight.tight_other_full hF hfcap hroot (by omega)
      (full_edge hxF f hn) hyz.symm
    omega
  have hg : φ.colour g ≠ c := fun he => φ.proper g f euz.ne (he.trans hf.symm)
  have hj : φ.colour j ≠ c := by
    intro he
    exact φ.proper j.symm f.symm exu.ne.symm
      ((φ.symmetric j.symm).trans (he.trans (hf.symm.trans (φ.symmetric f.symm).symm)))
  have eg := full_edge hxF g hg
  have huF := AuditTight.tight_other_full hF hfcap hroot (by omega) eg hyu.symm
  have ej := full_edge huF j hj
  have hpath := AuditBetaPath.tight_path_degree hF hroot.symm hyF hxF hyu hyz exz.ne eg ej.symm
  omega

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.r49c_six_cubic_triangle
