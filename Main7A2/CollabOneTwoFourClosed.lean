import Main7A2.CollabOneTwoFourResidualLabels
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates

def fixedFour (i j : Fin 16) : Bool :=
  (i.val==11 && j.val>=12 && j.val<14) ||
  (i.val>=12 && i.val<14 && j.val>=12 && j.val<14 && i != j) ||
  (i.val>=12 && i.val<14 && j.val>=3 && j.val<7) ||
  (i.val>=14 && i.val<16 && j.val<3)

theorem fixedFour_check : tables4.all (fun m => (List.finRange 16).all
    (fun i => (List.finRange 16).all (fun j => !fixedFour i j || digit m i j != 0)))=true := by decide

theorem fixedFour_edge (m : List Nat) (hm : m∈tables4) (i j : Fin 16)
    (h : fixedFour i j=true) : digit m i j≠0 := by
  have h1 := List.all_eq_true.mp fixedFour_check m hm
  have h2 := List.all_eq_true.mp h1 i (by simp)
  have h3 := List.all_eq_true.mp h2 j (by simp)
  simpa [h] using h3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_two_four_fives_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=4) : False := by
  classical
  let A := degreeClass G 2
  let D := degreeClass G 3
  let S := TwoSupports G
  let B := OneTwoResidual G
  obtain ⟨m,hm,p,hR,hC,hW,hE⟩ := one_two_four_residual_labels hc h2 hQ hbad h5
  have hD := (one_two_unique_bad_profile hc h2 hQ hbad).1
  have hS := (one_two_populations hc h2 hQ hbad).1
  let di : D ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hD)
  let si : S ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS)
  have hAdeg (v : V) (hv : v∈A) : G.degree v=2 := (mem_degreeClass G v 2).1 hv
  have hDdeg (v : V) (hv : v∈D) : G.degree v=3 := (mem_degreeClass G v 3).1 hv
  have hSdeg (v : V) (hv : v∈S) : G.degree v=6 := by
    obtain ⟨z,hz,e⟩ := two_support_mem.mp hv
    exact two_owner_full hc hz e
  have hBdeg (v : V) (hv : v∈B) : 5≤G.degree v := residual_degree_ge_five hv
  have hSB : Disjoint S B := residual_support_disjoint hc
  have hcover (v : V) : v∈A ∨ v∈D ∨ v∈S ∨ v∈B := by
    rcases one_two_cover hc h2 hQ hbad v with h|h|h|h
    · exact Or.inl ((mem_degreeClass G v 2).2 h)
    · exact Or.inr (Or.inl ((mem_degreeClass G v 3).2 h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hBsplit (v : V) (hv : v∈B) : v∈activeSix G ∨ v∈CleanSix G ∨ v∈degreeClass G 5 := by
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let lab (v : V) : Fin 16 :=
    if ha : v∈A then 11
    else if hd : v∈D then ⟨14+(di ⟨v,hd⟩).val,by have := (di ⟨v,hd⟩).isLt; omega⟩
    else if hs : v∈S then ⟨12+(si ⟨v,hs⟩).val,by have := (si ⟨v,hs⟩).isLt; omega⟩
    else p ⟨v,(((hcover v).resolve_left ha).resolve_left hd).resolve_left hs⟩
  have labA {v : V} (hv : v∈A) : lab v=11 := by simp [lab,hv]
  have labD {v : V} (hv : v∈D) : (lab v).val=14+(di ⟨v,hv⟩).val := by
    have hn : v∉A := by intro h; have := hAdeg v h; have := hDdeg v hv; omega
    simp [lab,hn,hv]
  have labS {v : V} (hv : v∈S) : (lab v).val=12+(si ⟨v,hv⟩).val := by
    have ha : v∉A := by intro h; have := hAdeg v h; have := hSdeg v hv; omega
    have hd : v∉D := by intro h; have := hDdeg v h; have := hSdeg v hv; omega
    simp [lab,ha,hd,hv]
  have labB {v : V} (hv : v∈B) : lab v=p ⟨v,hv⟩ := by
    have ha : v∉A := by intro h; have := hAdeg v h; have := hBdeg v hv; omega
    have hd : v∉D := by intro h; have := hDdeg v h; have := hBdeg v hv; omega
    have hs : v∉S := fun h => disjoint_left.mp hSB h hv
    simp [lab,ha,hd,hs]
  have rangeD {v : V} (hv : v∈D) : (lab v).val ≥ 14 ∧ (lab v).val<16 := by
    rw [labD hv]
    have := (di ⟨v,hv⟩).isLt
    omega
  have rangeS {v : V} (hv : v∈S) : (lab v).val ≥ 12 ∧ (lab v).val<14 := by
    rw [labS hv]
    have := (si ⟨v,hv⟩).isLt
    omega
  have rangeB {v : V} (hv : v∈B) : (lab v).val<11 := by
    rw [labB hv]
    rcases hBsplit v hv with h|h|h
    · have := hR ⟨v,hv⟩ h
      omega
    · have := (hC ⟨v,hv⟩ h).2
      omega
    · exact (hW ⟨v,hv⟩ h).2
  have hinj : Function.Injective lab := by
    intro v w he
    have he' := congrArg Fin.val he
    rcases hcover v with hv|hv|hv|hv <;> rcases hcover w with hw|hw|hw|hw
    · exact (Finset.card_le_one.mp (show A.card≤1 by exact h2.le)) v hv w hw
    · rw [labA hv] at he'
      have := rangeD hw
      omega
    · rw [labA hv] at he'
      have := rangeS hw
      omega
    · rw [labA hv] at he'
      have := rangeB hw
      omega
    · rw [labA hw] at he'
      have := rangeD hv
      omega
    · rw [labD hv,labD hw] at he'
      have hh : di ⟨v,hv⟩=di ⟨w,hw⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (di.injective hh)
    · have := rangeD hv; have := rangeS hw; omega
    · have := rangeD hv; have := rangeB hw; omega
    · rw [labA hw] at he'
      have := rangeS hv
      omega
    · have := rangeS hv; have := rangeD hw; omega
    · rw [labS hv,labS hw] at he'
      have hh : si ⟨v,hv⟩=si ⟨w,hw⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (si.injective hh)
    · have := rangeS hv; have := rangeB hw; omega
    · rw [labA hw] at he'
      have := rangeB hv
      omega
    · have := rangeB hv; have := rangeD hw; omega
    · have := rangeB hv; have := rangeS hw; omega
    · rw [labB hv,labB hw] at he
      exact congrArg Subtype.val (p.injective he)
  have fixedAS {v w : V} (hv : v∈A) (hw : w∈S) : digit m (lab v) (lab w)≠0 := by
    apply fixedFour_edge m hm
    have hh := rangeS hw
    rw [labA hv]
    simp [fixedFour,hh.1,hh.2]
  have fixedSS {v w : V} (hv : v∈S) (hw : w∈S) (e : G.Adj v w) : digit m (lab v) (lab w)≠0 := by
    apply fixedFour_edge m hm
    have h1 := rangeS hv
    have h2 := rangeS hw
    have hn : lab v≠lab w := fun h => e.ne (hinj h)
    simp [fixedFour,h1.1,h1.2,h2.1,h2.2,hn]
  have fixedSB {v w : V} (hv : v∈S) (hw : w∈B) (e : G.Adj v w) : digit m (lab v) (lab w)≠0 := by
    have hwC : w∈CleanSix G := by
      rcases hBsplit w hw with h|h|h
      · exact (active_two_nonadj hc h hv e).elim
      · exact h
      · exact (five_avoids_two_support hc ((mem_degreeClass G w 5).1 h) hv e.symm).elim
    have h1 := rangeS hv
    have h2 := hC ⟨w,hw⟩ hwC
    apply fixedFour_edge m hm
    rw [labB hw]
    simp [fixedFour,h1.1,h1.2,h2.1,h2.2]
  have fixedDB {v w : V} (hv : v∈D) (hw : w∈B) (e : G.Adj v w) : digit m (lab v) (lab w)≠0 := by
    have hh := (G.mem_neighborFinset v w).2 e
    rw [one_two_cubic_exact hc h2 hQ hbad (hDdeg v hv)] at hh
    have h1 := rangeD hv
    have h2 := hR ⟨w,hw⟩ hh
    apply fixedFour_edge m hm
    rw [labB hw]
    simp [fixedFour,h1.1,h1.2,h2]
  apply hc.no_six_colour
  apply colour_of_listed_matrix m (Or.inr (Or.inr hm)) ⟨lab,hinj⟩
  intro v w e
  change digit m (lab v) (lab w)≠0
  rcases hcover v with hv|hv|hv|hv <;> rcases hcover w with hw|hw|hw|hw
  · have := two_owner_full hc (hAdeg v hv) e
    have := hAdeg w hw
    omega
  · have := two_owner_full hc (hAdeg v hv) e
    have := hDdeg w hw
    omega
  · exact fixedAS hv hw
  · exact (disjoint_left.mp hSB (two_support_mem.mpr ⟨v,hAdeg v hv,e⟩) hw).elim
  · have := two_owner_full hc (hAdeg w hw) e.symm
    have := hDdeg v hv
    omega
  · have hh := (G.mem_neighborFinset v w).2 e
    rw [one_two_cubic_exact hc h2 hQ hbad (hDdeg v hv)] at hh
    have := (mem_filter.mp (mem_sdiff.mp hh).1).2
    have := hDdeg w hw
    omega
  · have hh := (G.mem_neighborFinset v w).2 e
    rw [one_two_cubic_exact hc h2 hQ hbad (hDdeg v hv)] at hh
    exact ((mem_sdiff.mp hh).2 (mem_union_left _ hw)).elim
  · exact fixedDB hv hw e
  · rw [digit_symm]
    exact fixedAS hw hv
  · have hh := (G.mem_neighborFinset w v).2 e.symm
    rw [one_two_cubic_exact hc h2 hQ hbad (hDdeg w hw)] at hh
    exact ((mem_sdiff.mp hh).2 (mem_union_left _ hv)).elim
  · exact fixedSS hv hw e
  · exact fixedSB hv hw e
  · exact (disjoint_left.mp hSB (two_support_mem.mpr ⟨w,hAdeg w hw,e.symm⟩) hv).elim
  · rw [digit_symm]
    exact fixedDB hw hv e.symm
  · rw [digit_symm]
    exact fixedSB hw hv e.symm
  · rw [labB hv,labB hw]
    exact hE ⟨v,hv⟩ ⟨w,hw⟩ e

end Main7A2.Collab
#print axioms Main7A2.Collab.fixedFour_check
#print axioms Main7A2.Collab.one_two_four_fives_impossible
