import Main7A2.R46CSixMixedArm
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFourRoot
variable {x y : V} (R : SixFourRoot G x y)
include R

/-- A retained six leaf prevents a common-colour arm from
having an exterior low endpoint, by a protected vacancy swap. -/
theorem r46c_retained_leaf_no_common_arm (hc : SevenCritical G)
    {s w z : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f = c) : False := by
  classical
  have hsz : s ≠ z := by intro h; rw [h] at hs; omega
  have hg : φ.colour g ≠ c := fun h =>
    φ.proper g f.symm hyz.symm (h.trans (hf.symm.trans (φ.symmetric f.symm).symm))
  let a := φ.colour l
  have hax := (R.coverage hc φ hcR hl).resolve_right (fun h => h l rfl)
  have hxcount := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hxcount
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  let P : QuarticPalette φ a b c := ⟨hax,(mem_filter.mp hb).2,fun h => hbn (by simp [h]),hcR⟩
  obtain ⟨ψ,P',hy,hstar,hkeep,hky⟩ := r46c_six_normalize_leg_y hc R hxz hyz hz φ P g hg
  let k := ψ.colour g
  have hf' : ψ.colour f = c := (hstar f).trans hf
  have hl' : ψ.colour l ≠ c := (hstar l).trans_ne hl
  have no_c (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hc' : c ∈ commonPresent ρ) (hl' : ρ.colour l ≠ c)
      (hf' : ρ.colour f = c) (hg' : ρ.colour g = k)
      (hky' : ρ.Missing y k) (hzc : ρ.Missing z c) : False := by
    have hsc := R.retained_six_missing hc hs hsx ρ hc' l hl'
    have hsk : ¬ ρ.Missing s k := by
      have hcount := ρ.degree_add_fanMissing R.edge s
      simp only [hs,hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
      have hkc : k ≠ c := fun h => (mem_filter.mp hc').2.2 (h ▸ hky')
      intro h
      have hsub : ({k,c}:Finset (Fin 7)) ⊆ ρ.retainedMissing univ s := by
        intro m hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,h⟩
        · exact mem_filter.mpr ⟨mem_univ _,hsc⟩
      have hh := card_le_card hsub
      rw [card_pair hkc] at hh
      omega
    have hys := (R.retained_leaf_link hc hs hsx ρ hc' hky' l hl').symm
    have hyw : (ρ.twoColour k c).Reachable y w := (show (ρ.twoColour k c).Adj y w from ⟨f,.inr hf'⟩).reachable
    have hwz : (ρ.twoColour k c).Reachable w z := (show (ρ.twoColour k c).Adj w z from ⟨g,.inl hg'⟩).reachable
    exact ρ.three_kempe_ends_separate l.ne hyz hsz
      (NearOrbit.endpoint_of_missing_present ρ hky' (mem_filter.mp hc').2.2)
      (NearOrbit.endpoint_of_present_missing ρ hsk hsc)
      (NearOrbit.endpoint_of_present_missing ρ (fun h => h g.symm ((ρ.symmetric g.symm).trans hg')) hzc)
      hys (hyw.trans hwz)
  have hzc : ¬ ψ.Missing z c := fun h => no_c ψ P'.common hl' hf' rfl hky h
  obtain ⟨m,hmz,_⟩ := r39c_six_low_missing_avoiding R hxz hyz hz ψ ∅ (by simp)
  have hmc : m ≠ c := fun h => hzc (h ▸ hmz)
  have hmk : m ≠ k := fun h => hmz g.symm ((ψ.symmetric g.symm).trans h.symm)
  have finish (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hc' : c ∈ commonPresent ρ) (hl' : ρ.colour l ≠ c)
      (hf' : ρ.colour f = c) (hg' : ρ.colour g = k)
      (hky' : ρ.Missing y k)
      {p : Fin 7} (hpy : ρ.Missing y p) (hpz : ρ.Missing z p)
      (hpk : p ≠ k) : False := by
    have hzc' : ¬ ρ.Missing z c := fun h => no_c ρ hc' hl' hf' hg' hky' h
    have hsc := R.retained_six_missing hc hs hsx ρ hc' l hl'
    have hpc : p ≠ c := fun h => (mem_filter.mp hc').2.2 (h ▸ hpy)
    have hcount := ρ.degree_add_fanMissing R.edge s
    simp only [hs,hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
    have hsp : ¬ ρ.Missing s p := by
      intro h
      have hsub : ({p,c}:Finset (Fin 7)) ⊆ ρ.retainedMissing univ s := by
        intro m hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,h⟩
        · exact mem_filter.mpr ⟨mem_univ _,hsc⟩
      have hh := card_le_card hsub
      rw [card_pair hpc] at hh
      omega
    have hys := (R.retained_leaf_link hc hs hsx ρ hc' hpy l hl').symm
    have hn := ρ.three_kempe_ends_separate l.ne hyz hsz
      (NearOrbit.endpoint_of_missing_present ρ hpy (mem_filter.mp hc').2.2)
      (NearOrbit.endpoint_of_present_missing ρ hsp hsc)
      (NearOrbit.endpoint_of_missing_present ρ hpz hzc') hys
    have hsep : ¬ (ρ.twoColour p c).Reachable z y := fun h => hn h.symm
    let σ := ρ.kempeSwap p c z
    have hR := common_outside_swap_preserve hc R.edge ρ hc' (.inr rfl) hpy hsep
    have hls := ρ.kempeSwap_colour_of_not_reachable p c l hsep
    have hfs := ρ.kempeSwap_colour_of_not_reachable p c f hsep
    have hgs : σ.colour g = k := (quartic_swap_edge_fixed ρ p c z g
      (hg'.trans_ne hpk.symm) (hg'.trans_ne (fun h => (mem_filter.mp hc').2.2 (h ▸ hky')))).trans hg'
    have hks := (ρ.missing_kempeSwap_of_not_reachable p c k z y hsep).2 hky'
    have hzs := (ρ.missing_kempeSwap p c c z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hpz)
    exact no_c σ (hR.symm ▸ hc') (hls.trans_ne hl') (hfs.trans hf') hgs hks hzs
  rcases R.coverage hc ψ P'.common hmc with hmx | hmy
  · obtain ⟨p,hpy,hpn⟩ := r39c_six_y_missing_avoiding R ψ {k} (by simp)
    have hpk : p ≠ k := by simpa using hpn
    obtain ⟨ρ,hX,hY,hS,hE,_,_,hpz⟩ :=
      quartic_exterior_swap hc R.edge hxz.symm hyz.symm ψ hmx hpy (.inl hmz)
    exact finish ρ (P'.transfer hX hY).common ((hS l).trans_ne hl')
      ((hS f).trans hf') (hE g hmk.symm hpk.symm) ((hY k).2 hky)
      ((hY p).2 hpy) (hpz.2 hmz) hpk
  · exact finish ψ P'.common hl' hf' rfl hky hmy hmz hmk

end SixFourRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.SixFourRoot.r46c_retained_leaf_no_common_arm
