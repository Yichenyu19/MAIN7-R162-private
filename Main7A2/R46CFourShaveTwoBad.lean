import Main7A2.R46CFourShaveKernel
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
open AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A one-colour shave cannot retain two low arms, one on either
the full root or the forced retained stem, and the other on a
different retained neighbour. This uses the cubic support theorem
inside the actual six-colour kernel. -/
theorem r46c_four_shave_two_bad (hc : SevenCritical G)
    {x y w u v z t : V} (e : G.Adj x y)
    (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hxw : x ≠ w) (hxu : x ≠ u) (hwu : w ≠ u)
    (hv : v = x ∨ v = w)
    (hxz : x ≠ z) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj v z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hfx : φ.Missing x (φ.colour f))
    (hg : φ.colour g ≠ c) (hj : φ.colour j ≠ c) (hd : φ.colour d ≠ c) : False := by
  classical
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  have hk : K.card = 6 := by simp [K]
  obtain ⟨F,hFH,hF,hroot,hX,hY,hH⟩ := r46c_four_shave_kernel hc.no_seven_colour hc.max_degree_le e hx hy φ c hcR
  have hFG : F ≤ G := hFH.trans (retained_le e φ K)
  have hcap (v : V) : F.degree v ≤ 6 := (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hH v)
  have hdx : F.degree x ≤ 6 := hcap x
  have hdy : F.degree y ≤ 3 := by
    have h := SimpleGraph.degree_le_of_le hFH (v := y)
    change H.degree y = 3 at hY
    change F.degree y ≤ H.degree y at h
    omega
  have hsum := hF.adj_degree_sum_ge hroot
  have hfK : φ.colour f ∈ K := mem_erase.mpr
    ⟨fun h => (mem_filter.mp hcR).2.1 (h ▸ hfx),mem_univ _⟩
  have hfw := r46c_forced_stem hc.no_seven_colour e φ K hFH
    (by rw [hk]; exact hF.uncolourable) hroot f hfK hfx
  have hgH : H.Adj v z := .inl ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩⟩
  have hjH : H.Adj y u := .inl ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
  have hdH : H.Adj u t := .inl ⟨d,mem_erase.mpr ⟨hd,mem_univ _⟩⟩
  have hzg : F.degree z ≤ 4 := (SimpleGraph.degree_le_of_le hFG).trans hz
  have htg : F.degree t ≤ 4 := (SimpleGraph.degree_le_of_le hFG).trans ht
  have full_edge {a b : V} (ha : F.degree a = 6) (eb : H.Adj a b) : F.Adj a b := by
    have h := SimpleGraph.degree_le_of_le hFH (v := a)
    change F.degree a ≤ H.degree a at h
    have hh := hH a
    change H.degree a ≤ 6 at hh
    have he : F.degree a = H.degree a := by omega
    exact AuditTight.star_of_degree_eq hFH he eb
  by_cases hy2 : F.degree y = 2
  · have hx6 : F.degree x = 6 := by omega
    rcases hv with rfl | rfl
    · have h := AuditTight.tight_other_full hF hcap hroot (by omega) (full_edge hx6 hgH) hyz.symm
      omega
    · have hw6 := AuditTight.tight_other_full hF hcap hroot.symm (by omega) hfw hxw.symm
      obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
      have h := tight_path_full_of_second_nonfull hF.uncolourable hroot
        (by omega) (by omega) hxw hxz hyz hfw (full_edge hw6 hgH).symm ψ
      omega
  have hy3 : F.degree y = 3 := by omega
  have hyu : F.Adj y u := AuditTight.star_of_degree_eq hFH (by rw [hy3]; exact hY.symm) hjH
  have hyv : F.Adj y v := hv.elim (fun h => h.symm ▸ hroot.symm) (fun h => h.symm ▸ hfw)
  have hvu : v ≠ u := hv.elim (fun h => h ▸ hxu) (fun h => h ▸ hwu)
  let N := F.neighborFinset y
  let A := N.filter (fun a => F.degree a = 6 ∧
    ∀ b, F.Adj a b → b ≠ y → 6 ≤ F.degree b + 1)
  have hA : 2 ≤ A.card := r46c_generic_cubic_two_good hF hcap (by decide) hy3
  have hvN : v ∈ N := (F.mem_neighborFinset y v).2 hyv
  have huN : u ∈ N := (F.mem_neighborFinset y u).2 hyu
  have hvA : v ∉ A := by
    intro h
    obtain ⟨_,hv6,hgood⟩ := mem_filter.mp h
    have hh := hgood z (full_edge hv6 hgH) hyz.symm
    omega
  have huA : u ∉ A := by
    intro h
    obtain ⟨_,hu6,hgood⟩ := mem_filter.mp h
    have hh := hgood t (full_edge hu6 hdH) hyt.symm
    omega
  have hsub : ({v,u}:Finset V) ⊆ N \ A := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_sdiff.mpr ⟨hvN,hvA⟩
    · exact mem_sdiff.mpr ⟨huN,huA⟩
  have h := card_le_card hsub
  rw [card_pair hvu,card_sdiff_of_subset (filter_subset _ _)] at h
  change 2 ≤ N.card - A.card at h
  have hN : N.card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree,hy3]
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_four_shave_two_bad
