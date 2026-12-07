import Main7A2.R49CSixCubicTriangle
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
open AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r49c_F_shave_finish (hc : SevenCritical G)
    {x y z r a : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hz : G.degree z = 4) (hxr : x ≠ r) (hxa : x ≠ a) (hxz : x ≠ z)
    (hya : y ≠ a) (hyz : y ≠ z) (hrz : r ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {d : Fin 7}
    (hd : d ∈ commonPresent φ) (hdz : ¬ φ.Missing z d)
    (f : (FanRoot G x y).Adj y r) (g : (FanRoot G x y).Adj r a)
    (j : (FanRoot G x y).Adj a z) (l : (FanRoot G x y).Adj x z)
    (n : (FanRoot G x y).Adj x r)
    (hf : φ.Missing x (φ.colour f)) (hg : φ.colour g ≠ d)
    (hj : φ.colour j ≠ d) (hl : φ.colour l ≠ d) (hn : φ.colour n ≠ d) : False := by
  classical
  let K := (univ : Finset (Fin 7)).erase d
  let H := φ.rootedRetention K
  have hk : K.card = 6 := by simp [K]
  obtain ⟨F,hFH,hF,hroot,hX,hY,hH⟩ :=
    r46c_four_shave_kernel hc.no_seven_colour hc.max_degree_le e hx hy φ d hd
  change F ≤ H at hFH
  change H.degree x = 6 at hX
  change H.degree y = 3 at hY
  change ∀ v, H.degree v ≤ 6 at hH
  have hFG := hFH.trans (retained_le e φ K)
  have hcap (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hH v)
  have hdx := SimpleGraph.degree_le_of_le hFH (v := x)
  have hdy := SimpleGraph.degree_le_of_le hFH (v := y)
  have hsum := hF.adj_degree_sum_ge hroot
  have hret {v w : V} (ed : (FanRoot G x y).Adj v w) (he : φ.colour ed ≠ d) : H.Adj v w :=
    .inl ⟨ed,mem_erase.mpr ⟨he,mem_univ _⟩⟩
  have full_edge {v w : V} (hv : F.degree v = 6) (ed : H.Adj v w) : F.Adj v w := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := v)
    have h2 := hH v
    have he : F.degree v = H.degree v := by omega
    exact AuditTight.star_of_degree_eq hFH he ed
  have hzH : H.degree z ≤ 3 := by
    have hle := SimpleGraph.degree_le_of_le (retained_le e φ K) (v := z)
    change H.degree z ≤ G.degree z at hle
    by_contra h
    have he : H.degree z = G.degree z := by omega
    obtain ⟨v,ed,hed⟩ := φ.exists_colour_of_not_missing hdz
    have hbad := AuditTight.star_of_degree_eq (retained_le e φ K) he (fanRoot_adj_iff.mp ed).1
    rcases hbad with ⟨ed',hm⟩ | hroot'
    · exact (mem_erase.mp hm).1 hed
    · rw [SimpleGraph.edge_adj] at hroot'
      rcases hroot'.1 with h | h
      · exact hxz h.1.symm
      · exact hyz h.1.symm
  have hzF : F.degree z ≤ 3 := (SimpleGraph.degree_le_of_le hFH).trans hzH
  have hfK : φ.colour f ∈ K := mem_erase.mpr
    ⟨fun he => (mem_filter.mp hd).2.1 (he ▸ hf),mem_univ _⟩
  have hfr := r46c_forced_stem hc.no_seven_colour e φ K hFH
    (by rw [hk]; exact hF.uncolourable) hroot f hfK hf
  by_cases hx6 : F.degree x = 6
  · have exz := full_edge hx6 (hret l hl)
    have hzy := hF.adj_degree_sum_ge exz
    have hy3 : F.degree y = 3 := by
      by_contra h
      have ht := AuditTight.tight_other_full hF hcap hroot (by omega) exz hyz.symm
      omega
    have hz3 : F.degree z = 3 := by
      by_contra h
      have ht := AuditTight.tight_other_full hF hcap exz (by omega) hroot hyz
      omega
    have exr := full_edge hx6 (hret n hn)
    exact r49c_six_cubic_triangle hF exz hx6 hz3 hyz.symm hrz.symm (by omega) hroot exr hfr.symm
  · have hy3 : F.degree y = 3 := by omega
    have hx5 : F.degree x = 5 := by omega
    have hr6 := AuditTight.tight_other_full hF hcap hroot.symm (by omega) hfr hxr.symm
    have era := full_edge hr6 (hret g hg)
    obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
    have ha6 := tight_path_full_of_second_nonfull hF.uncolourable hroot
      (by omega) (by omega) hxr hxa hya hfr era.symm ψ
    have eaz := full_edge ha6 (hret j hj)
    have hpath := tight_five_path_degree_ge hF.uncolourable hroot (by omega) (by omega)
      hfr era eaz hxr hxa hxz hya hyz hrz ψ
    omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_F_shave_finish
