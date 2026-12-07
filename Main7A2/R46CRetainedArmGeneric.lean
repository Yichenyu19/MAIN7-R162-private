import Main7A2.R45CNoFiveCleanJoint
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- In the projection retaining the entire deficit union, a two-edge
retained arm from a nonfull centre cannot end at a retained vacancy.
This works for an arbitrary number of common colours. -/
theorem r46c_retained_arm_missing_subset (hG : ¬ HasKColouring G k)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x ≤ k)
    (hy : G.degree y < k) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin k} (hp : φ.Missing z p) : p ∈ commonPresent φ := by
  classical
  by_contra hn
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hfw : H.Adj y w := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hf⟩⟩
  have hgz : H.Adj w z := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,hg⟩⟩
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    common_palette_tight_kernel hG e φ hx (by omega)
  have hwF := fy w hfw hxw.symm
  change F.degree w = K.card at hwF
  have hwH : H.degree w = K.card := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hh := hcap w
    change H.degree w ≤ K.card at hh
    omega
  have gF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgz
  have hdy := φ.degree_rootedRetention_add_missing K e y
  rw [common_palette_retained_missing φ y (.inr rfl)] at hdy
  have hny := φ.degree_add_fanMissing e y
  simp only [or_true,ite_true] at hdy hny
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdy
  change F.degree y = H.degree y at ey
  have hyF : F.degree y < K.card := by omega
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hzF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by exact hsum) hyF hxw hxz hyz (sy w hfw) gF.symm ψ
  change F.degree z = K.card at hzF
  have hle : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  have hcount := φ.degree_rootedRetention_add_missing K e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  change H.degree z + (φ.retainedMissing K z).card = K.card at hcount
  have hm : p ∈ φ.retainedMissing K z :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hp⟩
  have hp' := card_pos.mpr (show (φ.retainedMissing K z).Nonempty from ⟨p,hm⟩)
  omega

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.r46c_retained_arm_missing_subset
