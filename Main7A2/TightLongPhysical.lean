import Main7A2.TightLongClosure
import Main7A2.AuditSpecialLongGateway
open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Physical gateway: all path edges survive the same actual root deletion. -/
theorem tight_five_path_degree_ge {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y r s t : V} (e : G.Adj x y)
    (htight : G.degree x + G.degree y = k+2) (hy : G.degree y < k)
    (e₁ : G.Adj y r) (e₂ : G.Adj r s) (e₃ : G.Adj s t)
    (hxr : x ≠ r) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hrt : r ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    k ≤ G.degree t + 2 := by
  classical
  obtain ⟨A,T,_⟩ := TightPalette.exists_table hG e htight φ
  let L : TightPalette.LongPath G x y :=
    ⟨r,s,t,e,(fanRoot_adj_of_ne e₁.symm hxr.symm e₁.ne.symm).symm,
      fanRoot_adj_of_ne e₂ hxr.symm e₁.ne.symm,
      fanRoot_adj_of_ne e₃.symm hxt.symm hyt.symm,
      hys,hrt,hxt.symm,hyt.symm⟩
  exact L.degree_bound T hG hy

theorem critical_tight_five_path_degree_ge (hc : SevenCritical G)
    {x y r s t : V} (e : G.Adj x y)
    (htight : G.degree x + G.degree y = 9) (hy : G.degree y < 7)
    (e₁ : G.Adj y r) (e₂ : G.Adj r s) (e₃ : G.Adj s t)
    (hxr : x ≠ r) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hrt : r ≠ t) : 5 ≤ G.degree t := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have h := tight_five_path_degree_ge hc.no_seven_colour e htight hy
    e₁ e₂ e₃ hxr hxs hxt hys hyt hrt φ
  omega

/-- A donor seeing a degree-two parent cannot see a B centre.
This is the B half of DonorSpecialSeparation. -/
theorem donor_no_B (hc : SevenCritical G) {d w : V}
    (hd : d ∈ donorSet G) (edw : G.Adj d w) : w ∉ clmzB G := by
  intro hB
  obtain ⟨hw,z,ewz,hz⟩ := (mem_clmzB G w).1 hB
  obtain ⟨hnT,hnP,a,ha,hda⟩ := (mem_donorSet G d).1 hd
  obtain ⟨x,hx,hxa⟩ := (mem_parentSet G a).1 ha
  have h7d := (donor_degree_seven_and_no_low_neighbour hc hd).1
  have h7a := parent_degree G hc ha
  have hza : z ≠ a := by intro h; rw [h,h7a] at hz; omega
  have hzd : z ≠ d := by intro h; rw [h,h7d] at hz; omega
  have hzx : z ≠ x := by intro h; rw [h,hx] at hz; omega
  have hwa : w ≠ a := by intro h; rw [h,h7a] at hw; omega
  have hwx : w ≠ x := by intro h; rw [h,hx] at hw; omega
  have hdx : d ≠ x := by intro h; rw [h,hx] at h7d; omega
  have h := critical_tight_five_path_degree_ge hc ewz.symm (by omega) (by omega)
    edw.symm hda hxa.symm hzd hza hzx hwa hwx hdx
  omega

namespace AuditSpecial

theorem pure_B_long_of_critical (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7) :
    PureBLong G := by
  intro x y w q hx hy hxy hw hL eyw ewq hqy hnxq
  have hq := B_clean_donor_other_full hc hx hy hxy hw hL eyw ewq hqy
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxq : x ≠ q := by intro h; rw [h,hq] at hx; omega
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨eqt,htle⟩ := (mem_lowHits G q t).1 ht
  have htx : t ≠ x := by intro h; subst t; exact hnxq eqt.symm
  have hty : t ≠ y := by intro h; rw [h,hy] at htle; omega
  have htw : t ≠ w := by intro h; rw [h,hw] at htle; omega
  have hbound := critical_tight_five_path_degree_ge hc hxy (by omega) (by omega)
    eyw ewq eqt hxw hxq htx.symm hqy.symm hty.symm htw.symm
  rcases hd t with h | h | h <;> omega

theorem pure_edge_bound_of_exclusive (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_long hc hd hex (pure_B_long_of_critical hc hd)

end AuditSpecial
end Main7A2
