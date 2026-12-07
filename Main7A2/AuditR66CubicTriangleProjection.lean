import Main7A2.AuditR65DoublePFiveCard
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A retained triangle arm with a cubic endpoint cannot survive
the genuine five-colour projection, even if the direct leg is deleted. -/
theorem r66_retained_cubic_triangle_forbidden (hc : SevenCritical G)
    {x y w u z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hw : G.degree w = 7) (hu : G.degree u = 7) (hz : G.degree z = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj w u) (l : (FanRoot G x y).Adj u z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hj : φ.colour j ∉ commonPresent φ)
    (hl : φ.colour l ∉ commonPresent φ) : False := by
  classical
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxu : x ≠ u := by intro h; rw [h,hu] at hx; omega
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hyu : y ≠ u := by intro h; rw [h,hu] at hy; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hwz : w ≠ z := g.ne
  have hg := five_six_strong_arm_common hc e hx hy hxw hxz hyz (by omega) φ f g hf
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have ret {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ∉ commonPresent φ) : H.Adj a b :=
    .inl ⟨ed,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ := five_six_double_kernel hc e hx hy φ
  have fw := fy w (ret f hf) hxw.symm
  have hwH : H.degree w = 5 := by
    have h := SimpleGraph.degree_le_of_le hFH (v := w)
    change F.degree w ≤ H.degree w at h
    have h' := hcap w
    change H.degree w ≤ 5 at h'
    omega
  have jF := AuditTight.star_of_degree_eq hFH (fw.trans hwH.symm) (ret j hj)
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have fu := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega) (by omega) hxw hxu hyu (sy w (ret f hf)) jF.symm ψ
  have huH : H.degree u = 5 := by
    have h := SimpleGraph.degree_le_of_le hFH (v := u)
    change F.degree u ≤ H.degree u at h
    have h' := hcap u
    change H.degree u ≤ 5 at h'
    omega
  have lF := AuditTight.star_of_degree_eq hFH (fu.trans huH.symm) (ret l hl)
  have hpath := tight_five_path_degree_ge hF.uncolourable hroot
    (by omega) (by omega) (sy w (ret f hf)) jF lF hxw hxu hxz hyu hyz hwz ψ
  have hHG := common_retained_le e φ K
  have hle := SimpleGraph.degree_le_of_le hFH (v := z)
  have hle' := SimpleGraph.degree_le_of_le hHG (v := z)
  change F.degree z ≤ H.degree z at hle
  change H.degree z ≤ G.degree z at hle'
  have heq : H.degree z = G.degree z := by omega
  have hbad := AuditTight.star_of_degree_eq hHG heq (fanRoot_adj_iff.mp g.symm).1
  rcases hbad with ⟨ed,hm⟩ | hr
  · exact (mem_sdiff.mp hm).2 (by rw [← φ.symmetric g]; exact hg)
  · rw [SimpleGraph.edge_adj] at hr
    rcases hr.1 with h | h
    · exact hxz h.1.symm
    · exact hyz h.1.symm

/-- Two physical triangles at a retained cubic arm force the
cubic endpoint to present BOTH common colours in every root table. -/
theorem r66_retained_two_triangles_present (hc : SevenCritical G)
    {x y w u v z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hw : G.degree w = 7) (hu : G.degree u = 7) (hv : G.degree v = 7)
    (hz : G.degree z = 3) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj w u) (l : (FanRoot G x y).Adj u z)
    (j' : (FanRoot G x y).Adj w v) (l' : (FanRoot G x y).Adj v z)
    (hf : φ.colour f ∉ commonPresent φ) :
    ∀ c ∈ commonPresent φ, ¬ φ.Missing z c := by
  classical
  intro c hcR hm
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hg := five_six_strong_arm_common hc e hx hy hxw hxz hyz (by omega) φ f g hf
  have hgc : φ.colour g ≠ c := fun h => hm g.symm ((φ.symmetric g.symm).trans h)
  have hc2 := commonPresent_card hc e φ
  rw [hx,hy] at hc2
  have hpal : commonPresent φ = {φ.colour g,c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [card_pair hgc]; omega
  have hleg {s : V} (d : (FanRoot G x y).Adj s z) (hsw : s ≠ w) :
      φ.colour d ∉ commonPresent φ := by
    rw [hpal]
    simp only [mem_insert,mem_singleton]
    rintro (h | h)
    · exact φ.proper d.symm g.symm hsw ((φ.symmetric d.symm).trans (h.trans (φ.symmetric g.symm).symm))
    · exact hm d.symm ((φ.symmetric d.symm).trans h)
  have hju : φ.colour j ≠ φ.colour g := φ.proper j g l.ne
  have hjv : φ.colour j' ≠ φ.colour g := φ.proper j' g l'.ne
  by_cases h : φ.colour j = c
  · have h' : φ.colour j' ≠ c := fun h' => φ.proper j j' huv (h.trans h'.symm)
    exact r66_retained_cubic_triangle_forbidden hc e hx hy hw hv hz φ f g j' l' hf
      (by rw [hpal]; simp [hjv,h']) (hleg l' j'.ne.symm)
  · exact r66_retained_cubic_triangle_forbidden hc e hx hy hw hu hz φ f g j l hf
      (by rw [hpal]; simp [hju,h]) (hleg l j.ne.symm)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r66_retained_cubic_triangle_forbidden
#print axioms Main7A2.AuditSpecial.r66_retained_two_triangles_present
