import Main7A2.AuditR86NearSixCaseOne
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A genuine retained two-edge arm at a nonfull root cannot
have a vacancy in the retained palette. This is a projection
replacement for the needed four-vertex Kierstead-path rule;
no tightness of the original root is required. -/
theorem retained_arm_no_covered_vacancy {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y w t : V} (e : G.Adj x y) (hx : G.degree x ≤ k) (hy : G.degree y < k)
    (hwx : w ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w t)
    (hf : φ.colour f ∉ AuditGeneralPalette.commonPresent φ)
    (hg : φ.colour g ∉ AuditGeneralPalette.commonPresent φ)
    {a : Fin k} (ha : a ∉ AuditGeneralPalette.commonPresent φ) :
    ¬ φ.Missing t a := by
  classical
  intro hm
  let K := (univ : Finset (Fin k)) \ AuditGeneralPalette.commonPresent φ
  let H := φ.rootedRetention K
  have hfw : H.Adj y w := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hf⟩⟩
  have hgt : H.Adj w t := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,hg⟩⟩
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    AuditGeneralPalette.common_palette_tight_kernel hG e φ hx (by omega)
  have hfy := φ.degree_rootedRetention_add_missing K e y
  rw [AuditGeneralPalette.common_palette_retained_missing φ y (.inr rfl)] at hfy
  have hycnt := φ.degree_add_fanMissing e y
  simp only [or_true,ite_true] at hfy hycnt
  change H.degree y + _ = K.card + 1 at hfy
  change F.degree y = H.degree y at ey
  have hyF : F.degree y < K.card := by omega
  have hwF := fy w hfw hwx
  change F.degree w = K.card at hwF
  have hwH : H.degree w = K.card := by
    have hl := SimpleGraph.degree_le_of_le hFH (v := w)
    change F.degree w ≤ H.degree w at hl
    have hh := hcap w
    change H.degree w ≤ K.card at hh
    omega
  have hgtF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgt
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have htF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    hsum hyF hwx.symm htx.symm hty.symm (sy w hfw) hgtF.symm ψ
  change F.degree t = K.card at htF
  have htH := SimpleGraph.degree_le_of_le hFH (v := t)
  change F.degree t ≤ H.degree t at htH
  have htCnt := φ.degree_rootedRetention_add_missing K e t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at htCnt
  change H.degree t + _ = K.card at htCnt
  have hpos : 0 < (φ.retainedMissing K t).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ha⟩,hm⟩⟩
  omega

end Main7A2.AuditSpecial.NearSix
#print axioms Main7A2.AuditSpecial.NearSix.retained_arm_no_covered_vacancy
