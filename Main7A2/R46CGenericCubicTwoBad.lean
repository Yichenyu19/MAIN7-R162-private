import Main7A2.R46CGenericPivot
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditGeneralPalette
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- For a full--cubic root, every noncommon colour is either the
unique full-root vacancy or a cubic-root vacancy. -/
theorem r46c_cubic_coverage (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = k) (hy : G.degree y = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {a c : Fin k}
    (ha : φ.Missing x a) (hc : c ∈ commonPresent φ) :
    ∀ m, m = a ∨ m = c ∨ φ.Missing y m := by
  classical
  have hcount := φ.degree_add_fanMissing e x
  simp only [hx,true_or,ite_true] at hcount
  have hX : φ.retainedMissing univ x = {a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro m hm
      rw [mem_singleton] at hm
      subst m
      exact mem_filter.mpr ⟨mem_univ _,ha⟩
    · rw [card_singleton]; omega
  have hcard := commonPresent_card hG e φ
  rw [hx,hy] at hcard
  have hC : commonPresent φ = {c} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
    rw [card_singleton]
    omega
  intro m
  by_cases hm : φ.Missing x m
  · have h : m ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [hX,mem_singleton] at h
    exact .inl h
  by_cases hn : φ.Missing y m
  · exact .inr (.inr hn)
  have h : m ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hm,hn⟩
  rw [hC,mem_singleton] at h
  exact .inr (.inl h)

theorem r46c_generic_two_vacancies
    {x y z : V} (e : G.Adj x y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z + 2 ≤ k) (φ : ProperEdgeColouring (FanRoot G x y) k)
    (a : Fin k) : ∃ m, φ.Missing z m ∧ m ≠ a := by
  classical
  have hn := φ.degree_add_fanMissing e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hn
  obtain ⟨m,hm,hnm⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin k)).card < (φ.retainedMissing univ z).card by simp; omega)
  exact ⟨m,(mem_filter.mp hm).2,fun h => hnm (by simp [h])⟩

/-- Two bad full supports cannot coexist at a cubic root with
full third neighbour. The projection is valid for arbitrary k≥5. -/
theorem r46c_generic_cubic_two_bad (hG : ¬ HasKColouring G k)
    (hk : 5 ≤ k) {x y w u z t : V}
    (e : G.Adj x y) (hx : G.degree x = k) (hy : G.degree y = 3)
    (hw : G.degree w = k) (hu : G.degree u = k)
    (hxw : x ≠ w) (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z + 2 ≤ k) (ht : G.degree t + 2 ≤ k)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {a c : Fin k}
    (ha : φ.Missing x a) (hc : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f = a) (hj : φ.colour j = c) : False := by
  classical
  have hac : a ≠ c := fun h => (mem_filter.mp hc).2.1 (h ▸ ha)
  have hg := near_tight_low_arm hG e (by omega) (by omega) (by omega)
    hz hxw hxz hyz φ c (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2 f g (hf.trans_ne hac)
  have hdc : φ.colour d ≠ c := fun h =>
    φ.proper d j.symm hyt.symm (h.trans (hj.symm.trans (φ.symmetric j.symm).symm))
  have hcoverage := r46c_cubic_coverage hG e hx hy φ ha hc
  have finish (ρ : ProperEdgeColouring (FanRoot G x y) k)
      (ha' : ρ.Missing x a) (hc' : c ∈ commonPresent ρ)
      (hf' : ρ.colour f = a) (hg' : ρ.colour g = c)
      (hj' : ρ.colour j = c) (hdy : ρ.Missing y (ρ.colour d)) : False := by
    let b := ρ.colour d
    have hba : b ≠ a := fun h => hG ⟨ρ.restoreEdge a ha' (h ▸ hdy)⟩
    have hbc : b ≠ c := fun h => (mem_filter.mp hc').2.2 (h ▸ hdy)
    have hkeep (σ : ProperEdgeColouring (FanRoot G x y) k)
        (hax : σ.Missing x a) (haz : σ.Missing z a)
        (hf' : σ.colour f = a) (hg' : σ.colour g = c)
        (hj' : σ.colour j = c) (hd' : σ.colour d = b)
        (hby : σ.Missing y b) : False := by
      have e' := (fanRoot_adj_iff.mp f).1.symm
      have hwt : w ≠ t := by intro h; rw [← h,hw] at ht; omega
      have huz : u ≠ z := by intro h; rw [← h,hu] at hz; omega
      let j' : (FanRoot G w y).Adj y u :=
        (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm hwu.symm j.ne.symm).symm
      let d' : (FanRoot G w y).Adj u t :=
        fanRoot_adj_of_ne (fanRoot_adj_iff.mp d).1 hwu.symm j.ne.symm
      obtain ⟨ψ,hkeep,hy',_,_,_,_,hwc,_⟩ :=
        r46c_generic_arm_pivot σ e f g hxz.symm hyz.symm (hf'.symm ▸ hax) (hf'.symm ▸ haz)
      have hcW : ψ.Missing w c := hg' ▸ hwc
      have hJ := (hkeep j j' (quartic_pair_ne f.ne hyz)).trans hj'
      have hD := (hkeep d d' (quartic_pair_ne hwu.symm huz)).trans hd'
      obtain ⟨c',hc'⟩ := near_common_unique hG e' (by omega : G.degree w + G.degree y = k+3) ψ
      have hR : c' ∈ commonPresent ψ := by rw [hc']; simp
      have hnc : ψ.colour j' ≠ c' := fun h => (mem_filter.mp hR).2.1 (hJ.symm.trans h ▸ hcW)
      have h := near_tight_low_arm hG e' (by omega) (by omega) (by omega)
        ht hwu hwt hyt ψ c' (mem_filter.mp hR).2.1 (mem_filter.mp hR).2.2 j' d' hnc
      exact (mem_filter.mp hR).2.2 (hD.symm.trans h ▸ hy' b hby)
    by_cases haz : ρ.Missing z a
    · exact hkeep ρ ha' haz hf' hg' hj' rfl hdy
    obtain ⟨p,hpz,hpb⟩ := r46c_generic_two_vacancies e hxz hyz hz ρ b
    have hpc : p ≠ c := fun h => hpz g.symm ((ρ.symmetric g.symm).trans (hg'.trans h.symm))
    have hpa : p ≠ a := fun h => haz (h ▸ hpz)
    have hpy : ρ.Missing y p :=
      ((r46c_cubic_coverage hG e hx hy ρ ha' hc' p).resolve_left hpa).resolve_left hpc
    obtain ⟨σ,hX,hY,hS,hE,_,hza,_⟩ :=
      r46c_generic_exterior_swap hG e hxz.symm hyz.symm ρ ha' hpy (.inr hpz)
    exact hkeep σ ((hX a).2 ha') (hza.2 hpz) ((hS f).trans hf')
      ((hE g (hg'.trans_ne hac.symm) (hg'.trans_ne hpc.symm)).trans hg')
      ((hS j).trans hj') (hE d hba hpb.symm) ((hY b).2 hdy)
  by_cases hdy : φ.Missing y (φ.colour d)
  · exact finish φ ha hc hf hg hj hdy
  have hda : φ.colour d = a := ((hcoverage _).resolve_right (fun h => h.elim hdc hdy))
  obtain ⟨p,hpt,hpc⟩ := r46c_generic_two_vacancies e hxt hyt ht φ c
  have hpa : p ≠ a := fun h => hpt d.symm ((φ.symmetric d.symm).trans (hda.trans h.symm))
  have hpy : φ.Missing y p := ((hcoverage p).resolve_left hpa).resolve_left hpc
  obtain ⟨hx',hy'⟩ := r46c_generic_exterior_separation hG e φ hxt.symm hyt.symm ha hpy (.inr hpt)
  let ρ := φ.kempeSwap a p t
  have hX : ∀ m, ρ.Missing x m ↔ φ.Missing x m :=
    fun m => φ.missing_kempeSwap_of_not_reachable a p m t x hx'
  have hY : ∀ m, ρ.Missing y m ↔ φ.Missing y m :=
    fun m => φ.missing_kempeSwap_of_not_reachable a p m t y hy'
  have hc' : c ∈ commonPresent ρ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hc).2.1 ((hX c).1 h),
    fun h => (mem_filter.mp hc).2.2 ((hY c).1 h)⟩
  have htu : (φ.twoColour a p).Reachable t u :=
    (show (φ.twoColour a p).Adj t u from ⟨d.symm,.inl ((φ.symmetric d.symm).trans hda)⟩).reachable
  have hD : ρ.colour d = p := by
    rw [φ.kempeSwap_colour_of_reachable a p d htu.symm.symm,hda,Equiv.swap_apply_left]
  have hG' : ρ.colour g = c := by
    by_cases hr : (φ.twoColour a p).Reachable t w
    · rw [φ.kempeSwap_colour_of_reachable a p g hr,hg,Equiv.swap_apply_of_ne_of_ne hac.symm hpc.symm]
    · exact (φ.kempeSwap_colour_of_not_reachable a p g hr).trans hg
  exact finish ρ ((hX a).2 ha) hc'
    ((φ.kempeSwap_colour_of_not_reachable a p f hy').trans hf) hG'
    ((φ.kempeSwap_colour_of_not_reachable a p j hy').trans hj)
    (by rw [hD]; exact (hY p).2 hpy)

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.r46c_cubic_coverage
#print axioms Main7A2.AuditGeneralPalette.r46c_generic_two_vacancies
#print axioms Main7A2.AuditGeneralPalette.r46c_generic_cubic_two_bad
