import Main7A2.R46CFourThirdArmForced
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
open AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r46c_four_palette_coverage (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (ha : φ.Missing x a) (hb : b ∈ commonPresent φ) (hcR : c ∈ commonPresent φ)
    (hbc : b ≠ c) :
    ∀ m, m = a ∨ m = b ∨ m = c ∨ φ.Missing y m := by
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
  have hcard := commonPresent_card hc e φ
  rw [hx,hy] at hcard
  have hC : commonPresent φ = {b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro m hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    · rw [card_pair hbc]; omega
  intro m
  by_cases hm : φ.Missing x m
  · have h : m ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [hX,mem_singleton] at h
    exact .inl h
  by_cases hn : φ.Missing y m
  · exact .inr (.inr (.inr hn))
  have h : m ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hm,hn⟩
  rw [hC] at h
  simp only [mem_insert,mem_singleton] at h
  exact .inr (h.elim Or.inl (fun h => .inr (.inl h)))

theorem r46c_four_low_vacancy_avoid_two
    {x y z : V} (e : G.Adj x y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 4) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (a b : Fin 7) : ∃ m, φ.Missing z m ∧ m ≠ a ∧ m ≠ b := by
  classical
  have hcount := φ.degree_add_fanMissing e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hcard : ({a,b}:Finset (Fin 7)).card ≤ 2 := by
    have h := card_insert_le a ({b}:Finset (Fin 7))
    simpa using h
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset (Fin 7)).card < (φ.retainedMissing univ z).card by omega)
  exact ⟨m,(mem_filter.mp hm).2,fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩

/-- Three distinct full supports with exterior quartic-or-lower
arms cannot occupy all three nonroot stems of a full--quartic root. -/
theorem r46c_four_three_arms_impossible (hc : SevenCritical G)
    {x y w u v z t s : V} (e : G.Adj x y)
    (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hw : G.degree w = 7) (hu : G.degree u = 7) (hv : G.degree v = 7)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxv : x ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hyz : y ≠ z) (hyt : y ≠ t) (hys : y ≠ s)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4) (hs : G.degree s ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (ha : φ.Missing x a) (hb : b ∈ commonPresent φ) (hcR : c ∈ commonPresent φ)
    (hbc : b ≠ c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (l : (FanRoot G x y).Adj y v) (n : (FanRoot G x y).Adj v s)
    (hf : φ.colour f = a) (hg : φ.colour g = b)
    (hj : φ.colour j = b) (hl : φ.colour l = c) : False := by
  classical
  have hxz : x ≠ z := by intro h; rw [← h,hx] at hz; omega
  have hxs : x ≠ s := by intro h; rw [← h,hx] at hs; omega
  have hab : a ≠ b := fun h => (mem_filter.mp hb).2.1 (h ▸ ha)
  have hac : a ≠ c := fun h => (mem_filter.mp hcR).2.1 (h ▸ ha)
  have hd : φ.colour d = c := by
    by_contra h
    exact r46c_four_shave_two_bad hc e hx hy hxw hxu hwu (.inr rfl) hxz hyz hyt hz ht
      φ hcR f g j d (hf.symm ▸ ha) (hg.trans_ne hbc) (hj.trans_ne hbc) h
  have force (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hax : ρ.Missing x a) (hb' : b ∈ commonPresent ρ) (hc' : c ∈ commonPresent ρ)
      (hf' : ρ.colour f = a) (hg' : ρ.colour g = b)
      (hj' : ρ.colour j = b) (hd' : ρ.colour d = c) (hl' : ρ.colour l = c)
      (hza : ρ.Missing z a) : ρ.colour n = a :=
    r46c_four_third_arm_forced hc e hx hy hw hu hv hxw hxu hxv hwu hwv huv hxz hyz hyt hys
      hz ht hs ρ hax hb' hc' hab hac hbc f g j d l n hf' hg' hj' hd' hl' hza
  have normalize (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hax : ρ.Missing x a) (hb' : b ∈ commonPresent ρ) (hc' : c ∈ commonPresent ρ)
      (hg' : ρ.colour g = b) (q : Fin 7) :
      ∃ σ : ProperEdgeColouring (FanRoot G x y) 7,
        σ.Missing z a ∧ σ.Missing x a ∧ b ∈ commonPresent σ ∧ c ∈ commonPresent σ ∧
        (∀ {v : V} (e : (FanRoot G x y).Adj y v), σ.colour e = ρ.colour e) ∧
        (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
          ρ.colour e = b ∨ ρ.colour e = c → σ.colour e = ρ.colour e) ∧
        (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
          ρ.colour e = q → q ≠ a → σ.colour e = ρ.colour e) := by
    by_cases hza : ρ.Missing z a
    · exact ⟨ρ,hza,hax,hb',hc',fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
    obtain ⟨p,hpz,hpc,hpq⟩ := r46c_four_low_vacancy_avoid_two e hxz hyz hz ρ c q
    have hpa : p ≠ a := fun h => hza (h ▸ hpz)
    have hpb : p ≠ b := fun h => hpz g.symm ((ρ.symmetric g.symm).trans (hg'.trans h.symm))
    have hpy := (((r46c_four_palette_coverage hc e hx hy ρ hax hb' hc' hbc p).resolve_left hpa).resolve_left hpb).resolve_left hpc
    obtain ⟨σ,hX,hY,hS,hE,_,hza',_⟩ :=
      quartic_exterior_swap hc e hxz.symm hyz.symm ρ hax hpy (.inr hpz)
    have hbσ : b ∈ commonPresent σ := mem_filter.mpr ⟨mem_univ _,
      fun h => (mem_filter.mp hb').2.1 ((hX b).1 h),
      fun h => (mem_filter.mp hb').2.2 ((hY b).1 h)⟩
    have hcσ : c ∈ commonPresent σ := mem_filter.mpr ⟨mem_univ _,
      fun h => (mem_filter.mp hc').2.1 ((hX c).1 h),
      fun h => (mem_filter.mp hc').2.2 ((hY c).1 h)⟩
    refine ⟨σ,hza'.2 hpz,(hX a).2 hax,hbσ,hcσ,hS,?_,?_⟩
    · intro v w ed h
      rcases h with h | h
      · exact hE ed (h.trans_ne hab.symm) (h.trans_ne hpb.symm)
      · exact hE ed (h.trans_ne hac.symm) (h.trans_ne hpc.symm)
    · intro v w ed h hqa
      exact hE ed (h.trans_ne hqa) (h.trans_ne hpq.symm)
  obtain ⟨ρ,hza,hax,hb',hc',hS,hE,_⟩ := normalize φ ha hb hcR hg a
  have hf' := (hS f).trans hf
  have hg' := (hE g (.inl hg)).trans hg
  have hj' := (hS j).trans hj
  have hd' := (hE d (.inr hd)).trans hd
  have hl' := (hS l).trans hl
  have hn' := force ρ hax hb' hc' hf' hg' hj' hd' hl' hza
  obtain ⟨m,hms,hmb,hmc⟩ := r46c_four_low_vacancy_avoid_two e hxs hys hs ρ b c
  have hma : m ≠ a := fun h => hms n.symm ((ρ.symmetric n.symm).trans (hn'.trans h.symm))
  have hmy := (((r46c_four_palette_coverage hc e hx hy ρ hax hb' hc' hbc m).resolve_left hma).resolve_left hmb).resolve_left hmc
  obtain ⟨hsx,hsy⟩ := r46c_generic_exterior_separation hc.no_seven_colour e ρ hxs.symm hys.symm hax hmy (.inr hms)
  let σ := ρ.kempeSwap a m s
  have hX : ∀ p, σ.Missing x p ↔ ρ.Missing x p := fun p => ρ.missing_kempeSwap_of_not_reachable a m p s x hsx
  have hY : ∀ p, σ.Missing y p ↔ ρ.Missing y p := fun p => ρ.missing_kempeSwap_of_not_reachable a m p s y hsy
  have hbσ : b ∈ commonPresent σ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hb').2.1 ((hX b).1 h),
    fun h => (mem_filter.mp hb').2.2 ((hY b).1 h)⟩
  have hcσ : c ∈ commonPresent σ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hc').2.1 ((hX c).1 h),
    fun h => (mem_filter.mp hc').2.2 ((hY c).1 h)⟩
  have hG := (quartic_swap_edge_fixed ρ a m s g (hg'.trans_ne hab.symm) (hg'.trans_ne hmb.symm)).trans hg'
  have hD := (quartic_swap_edge_fixed ρ a m s d (hd'.trans_ne hac.symm) (hd'.trans_ne hmc.symm)).trans hd'
  have hsv : (ρ.twoColour a m).Reachable s v :=
    (show (ρ.twoColour a m).Adj s v from ⟨n.symm,.inl ((ρ.symmetric n.symm).trans hn')⟩).reachable
  have hN : σ.colour n = m := by
    rw [ρ.kempeSwap_colour_of_reachable a m n hsv,hn',Equiv.swap_apply_left]
  obtain ⟨τ,hza',hxa',hbτ,hcτ,hS',hE',hM'⟩ := normalize σ ((hX a).2 hax) hbσ hcσ hG m
  have hnτ := force τ hxa' hbτ hcτ
    ((hS' f).trans ((ρ.kempeSwap_colour_of_not_reachable a m f hsy).trans hf'))
    ((hE' g (.inl hG)).trans hG)
    ((hS' j).trans ((ρ.kempeSwap_colour_of_not_reachable a m j hsy).trans hj'))
    ((hE' d (.inr hD)).trans hD)
    ((hS' l).trans ((ρ.kempeSwap_colour_of_not_reachable a m l hsy).trans hl')) hza'
  exact hma (hN.symm.trans ((hM' n hN hma).symm.trans hnτ))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_four_palette_coverage
#print axioms Main7A2.AuditSpecial.r46c_four_low_vacancy_avoid_two
#print axioms Main7A2.AuditSpecial.r46c_four_three_arms_impossible
