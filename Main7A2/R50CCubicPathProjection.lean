import Main7A2.R49CFClosed
import Main7A2.AuditR73FourCubicMixedClosed
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

/-- The five-vertex physical path y,x,u,w,z cannot survive the
common-colour shave if the last vertex is cubic. -/
theorem r50c_cubic_path_leg_common (hc : SevenCritical G)
    {u w z : V} (hyu : y ≠ u) (hxw : x ≠ w) (hyw : y ≠ w)
    (hxz : x ≠ z) (hyz : y ≠ z) (huz : u ≠ z)
    (hz : G.degree z = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj x u) (g : (FanRoot G x y).Adj u w)
    (j : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) (hg : φ.colour g ≠ c) :
    φ.colour j = c := by
  classical
  by_contra hj
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hc.no_seven_colour R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  change F ≤ H at hFH
  change EdgeMinimalObstruction F 6 at hF
  change ∀ v, H.degree v ≤ 6 at hcap
  have hxF : F.degree x = 5 := by rw [R.dx] at hdx; omega
  have hyF : F.degree y = 3 := by rw [R.dy] at hdy; omega
  have hfcap (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  have hret {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ c) : H.Adj a b :=
    .inl ⟨ed,mem_erase.mpr ⟨hn,mem_univ _⟩⟩
  have hxH : H.degree x = 5 := by
    have h := φ.degree_rootedRetention_add_missing K R.edge x
    have hc' := φ.degree_add_fanMissing R.edge x
    simp only [true_or,ite_true] at h hc'
    have he : φ.retainedMissing K x = φ.retainedMissing univ x := by
      ext m
      simp only [retainedMissing,mem_filter,mem_univ,true_and]
      change (m ∈ (univ : Finset (Fin 7)).erase c ∧ φ.Missing x m) ↔ φ.Missing x m
      constructor
      · exact And.right
      · intro hm
        exact ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hcR).2.1 (h ▸ hm),mem_univ _⟩,hm⟩
    rw [he] at h
    change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at h
    have hk : K.card = 6 := by simp [K]
    rw [R.dx] at hc'
    omega
  have ef := AuditTight.star_of_degree_eq hFH (hxF.trans hxH.symm) (hret f hf)
  have huF := AuditTight.tight_other_full hF hfcap hroot (by omega) ef hyu.symm
  have full_edge {a b : V} (ha : F.degree a = 6) (ed : H.Adj a b) : F.Adj a b := by
    have h := SimpleGraph.degree_le_of_le hFH (v := a)
    have h' := hcap a
    have he : F.degree a = H.degree a := by omega
    exact AuditTight.star_of_degree_eq hFH he ed
  have eg := full_edge huF (hret g hg)
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot.symm
  have hwF := tight_path_full_of_second_nonfull hF.uncolourable hroot.symm
    (by omega) (by omega) hyu hyw hxw ef eg.symm ψ
  have ej := full_edge hwF (hret j hj)
  have hpath := tight_five_path_degree_ge hF.uncolourable hroot.symm (by omega) (by omega)
    ef eg ej hyu hyw hyz hxw hxz huz ψ
  have hFG := hFH.trans (AuditGeneralPalette.retained_le R.edge φ K)
  have hle : F.degree z ≤ G.degree z := SimpleGraph.degree_le_of_le hFG
  omega

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r50c_cubic_path_leg_common
