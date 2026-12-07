import Main7A2.R47CHTriangleLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

/-- Two retained edges from the six root to an exterior six vertex
force that vertex to miss the deleted common colour. -/
theorem r47c_six_twohop_missing (hc : SevenCritical G)
    {z a : V} (hyz : y ≠ z) (hxa : x ≠ a) (hya : y ≠ a)
    (ha : G.degree a = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj x z) (g : (FanRoot G x y).Adj z a)
    (hf : φ.colour f ≠ c) (hg : φ.colour g ≠ c) :
    φ.Missing a c := by
  classical
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  obtain ⟨c',hc'⟩ := R.common_singleton hc φ
  have he : commonPresent φ = {c} := by
    have h := hcR
    rw [hc',mem_singleton] at h
    rw [hc',h]
  have hk : K.card = 6 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,he,card_singleton]
  have hfH : H.Adj x z := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,by rw [he,mem_singleton]; exact hf⟩⟩
  have hgH : H.Adj z a := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,by rw [he,mem_singleton]; exact hg⟩⟩
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    AuditGeneralPalette.common_palette_tight_kernel hc.no_seven_colour R.edge φ (by rw [R.dx]; decide) (by rw [R.dy]; decide)
  change EdgeMinimalObstruction F K.card at hF
  change F ≤ H at hFH
  change ∀ v, H.degree v ≤ K.card at hcap
  change F.degree x = H.degree x at ex
  change F.degree y = H.degree y at ey
  change F.degree x + F.degree y = K.card + 2 at hsum
  have hxH := φ.degree_rootedRetention_add_missing K R.edge x
  have hmX : φ.retainedMissing K x = φ.retainedMissing univ x :=
    AuditGeneralPalette.common_palette_retained_missing φ x (.inl rfl)
  rw [hmX] at hxH
  have hx := φ.degree_add_fanMissing R.edge x
  simp only [true_or,ite_true] at hxH hx
  change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at hxH
  have hxF : F.degree x < K.card := by rw [R.dx] at hx; omega
  have hfcap (u : V) : F.degree u ≤ K.card :=
    (SimpleGraph.degree_le_of_le hFH (v := u)).trans (hcap u)
  have hfx := AuditTight.star_of_degree_eq hFH ex hfH
  have hzF := AuditTight.tight_other_full hF hfcap hroot hsum hfx hyz.symm
  change F.degree z = K.card at hzF
  have hzH : H.degree z = K.card := by
    have h1 : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
    have h2 := hcap z
    change H.degree z ≤ K.card at h2
    omega
  have hgF := AuditTight.star_of_degree_eq hFH (hzF.trans hzH.symm) hgH
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot.symm
  have haF := tight_path_full_of_second_nonfull hF.uncolourable hroot.symm
    (by omega) hxF hyz hya hxa hfx hgF.symm ψ
  change F.degree a = K.card at haF
  have hsub : H ≤ G := AuditGeneralPalette.retained_le R.edge φ K
  have haH : H.degree a = G.degree a := by
    have h1 : F.degree a ≤ H.degree a := SimpleGraph.degree_le_of_le hFH
    have h2 : H.degree a ≤ G.degree a := SimpleGraph.degree_le_of_le hsub
    omega
  intro u ed hcol
  have hret := AuditTight.star_of_degree_eq hsub haH (fanRoot_adj_iff.mp ed).1
  rcases hret with ⟨ed',hm⟩ | hr
  · exact (mem_sdiff.mp hm).2 (by rw [he,mem_singleton]; exact hcol)
  · rw [SimpleGraph.edge_adj] at hr
    rcases hr.1 with h | h
    · exact hxa h.1.symm
    · exact hya h.1.symm

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r47c_six_twohop_missing
