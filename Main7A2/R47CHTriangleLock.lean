import Main7A2.R47CHPool
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

theorem r47c_triangle_six_retained (hc : SevenCritical G)
    {t w : V} (ht : G.degree t = 6) (htx : t ≠ x)
    (hw : G.degree w = 7)
    (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y t)
    (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w t) :
    φ.colour l ≠ c := by
  classical
  intro hl
  have htw : t ≠ w := by intro he; rw [he,hw] at ht; omega
  have hf : φ.colour f ≠ c := fun he => φ.proper l f htw (hl.trans he.symm)
  have hg : φ.colour g ≠ c := by
    intro he
    exact φ.proper l.symm g.symm f.ne
      ((φ.symmetric l.symm).trans (hl.trans (he.symm.trans (φ.symmetric g.symm).symm)))
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hc.no_seven_colour R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hfH : H.Adj y w := .inl ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩⟩
  have hgH : H.Adj w t := .inl ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩⟩
  have hwF := fy w hfH hxw.symm
  have hwH : H.degree w = 6 := by
    have hh := SimpleGraph.degree_le_of_le hFH (v := w)
    have hc' := hcap w
    change F.degree w ≤ H.degree w at hh
    change H.degree w ≤ 6 at hc'
    omega
  have hgF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgH
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have htF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by rw [R.dx] at hdx; rw [R.dy] at hdy; omega)
    (by rw [R.dy] at hdy; omega) hxw htx.symm l.ne
    (sy w hfH) hgF.symm ψ
  have hsub : H ≤ G := AuditGeneralPalette.retained_le R.edge φ K
  have htH : H.degree t = 6 := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := t)
    have h2 := SimpleGraph.degree_le_of_le hsub (v := t)
    change F.degree t ≤ H.degree t at h1
    change H.degree t ≤ G.degree t at h2
    omega
  have htY := AuditTight.star_of_degree_eq hsub (htH.trans ht.symm) (fanRoot_adj_iff.mp l).1.symm
  rcases htY with ⟨ed,hm⟩ | hr
  · exact (mem_erase.mp hm).1 ((φ.symmetric ed).trans hl)
  · rw [SimpleGraph.edge_adj] at hr
    rcases hr.1 with he | he
    · exact htx he.1
    · exact l.ne he.1.symm

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r47c_triangle_six_retained
