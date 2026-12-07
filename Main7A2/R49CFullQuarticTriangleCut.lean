import Main7A2.R48CFDoubleTriangle
import Main7A2.AuditR71CubicFourBound
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The full side of a real 7--4 root also retains its entire
star in the five-colour kernel. A retained low stem is impossible. -/
theorem r49c_full_quartic_stem_common (hc : SevenCritical G)
    {x y z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z) :
    φ.colour f ∈ commonPresent φ := by
  classical
  by_contra hn
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    four_seven_double_kernel hc e hx hy φ
  change F ≤ H at hFH
  have hxH : H.degree x = 5 := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := x)
    have h2 := hcap x
    change H.degree x ≤ 5 at h2
    omega
  have hfH : H.Adj x z := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
  have hfF := AuditTight.star_of_degree_eq hFH (hdx.trans hxH.symm) hfH
  have hfcap (u : V) : F.degree u ≤ 5 :=
    (SimpleGraph.degree_le_of_le hFH (v := u)).trans (hcap u)
  have hfull := AuditTight.tight_other_full hF hfcap hroot (by omega) hfF hyz.symm
  have hle := SimpleGraph.degree_le_of_le (hFH.trans (common_retained_le e φ K)) (v := z)
  omega

/-- A two-edge arm from the full side cannot survive if its low
endpoint loses any edge in the projection and has original degree ≤4. -/
theorem r49c_full_quartic_triangle_cut (hc : SevenCritical G)
    {x y z u : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (hg : φ.colour g ∉ commonPresent φ) :
    φ.colour j ∈ commonPresent φ := by
  classical
  by_contra hj
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hf := r49c_full_quartic_stem_common hc e hx hy hyz hz φ f
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    four_seven_double_kernel hc e hx hy φ
  change F ≤ H at hFH
  have hxH : H.degree x = 5 := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := x)
    have h2 := hcap x
    change H.degree x ≤ 5 at h2
    omega
  have ret {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ∉ commonPresent φ) : H.Adj a b :=
    .inl ⟨ed,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
  have hgF := AuditTight.star_of_degree_eq hFH (hdx.trans hxH.symm) (ret g hg)
  have hfcap (v : V) : F.degree v ≤ 5 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  have huF := AuditTight.tight_other_full hF hfcap hroot (by omega) hgF hyu.symm
  have huH : H.degree u = 5 := by
    have h1 := SimpleGraph.degree_le_of_le hFH (v := u)
    have h2 := hcap u
    change H.degree u ≤ 5 at h2
    omega
  have hjF := AuditTight.star_of_degree_eq hFH (huF.trans huH.symm) (ret j hj)
  have hzF := AuditBetaPath.tight_path_degree hF hroot.symm hdy hdx
    hyu hyz f.ne hgF hjF.symm
  have hHG := common_retained_le e φ K
  have hle := SimpleGraph.degree_le_of_le hFH (v := z)
  have hle' := SimpleGraph.degree_le_of_le hHG (v := z)
  change F.degree z ≤ H.degree z at hle
  change H.degree z ≤ G.degree z at hle'
  have heq : H.degree z = G.degree z := by omega
  have hbad := AuditTight.star_of_degree_eq hHG heq (fanRoot_adj_iff.mp f.symm).1
  rcases hbad with ⟨ed,hm⟩ | hr
  · exact (mem_sdiff.mp hm).2 (by rw [← φ.symmetric f]; exact hf)
  · rw [SimpleGraph.edge_adj] at hr
    rcases hr.1 with h | h
    · exact f.ne h.1.symm
    · exact hyz h.1.symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_full_quartic_stem_common
#print axioms Main7A2.AuditSpecial.r49c_full_quartic_triangle_cut
