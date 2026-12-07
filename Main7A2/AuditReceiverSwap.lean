import Main7A2.AuditReceiverSlots

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditReceiver

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

private theorem endpoint' {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem endpoint_rev {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : ¬ φ.Missing v m) (hg : φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hm
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hg f hf).elim

/-- A six-neighbour on a non-gamma stem occupies five link slots and
excludes even one cubic remote arm on another non-gamma stem. -/
theorem six_stem_excludes_arm (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a : Arm G x y) (ha : φ.colour a.stem ≠ γ)
    {s : V} (hs : G.degree s = 6)
    (e : (FanRoot G x y).Adj y s) (he : φ.colour e ≠ γ) : False := by
  classical
  have hla := a.colour_leg hc hxy hx hy φ γ hpx hpy ha
  have hcard := a.slot_card φ hxy
  have hsome : ∃ m ∈ a.slots φ, m ≠ φ.colour e := by
    by_contra h
    have hsub : a.slots φ ⊆ {φ.colour e} := by
      intro m hm
      have hme : m = φ.colour e := by
        by_contra hn
        exact h ⟨m,hm,hn⟩
      simpa using hme
    have hb := card_le_card hsub
    simp only [card_singleton] at hb
    omega
  obtain ⟨m,hm,hme⟩ := hsome
  obtain ⟨hmc,hzm⟩ := (a.slot_mem φ m).1 hm
  have hmg : m ≠ γ := fun heq => hzm a.leg (hla.trans heq.symm)
  have hsg := AuditTight.six_stem_missing hc hxy hx hy hs φ γ hpx hpy e he
  have hsx : s ≠ x := by intro h; subst s; omega
  have hsy : s ≠ y := e.ne.symm
  have hsz : s ≠ a.z := by intro h; have hd := a.hz; rw [← h] at hd; omega
  have hsm : ¬ φ.Missing s m := by
    intro hm'
    have h := φ.degree_add_fanMissing hxy s
    simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at h
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,hm']
      · simp [retainedMissing,hsg]
    have hh := card_le_card hsub
    simp [hmg] at hh
    omega
  obtain ⟨r,hr,hmr,hgr,hrz,hrs⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧
        r ≠ a.z ∧ r ≠ s := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,a.hxz,hsx.symm⟩
    · exact ⟨y,.inr rfl,h,hpy,a.hyz,hsy.symm⟩
  have la := AuditTight.remote_low_arm_link hc hxy hx hy (by rw [a.hz]; decide)
    a.hxw a.hxz a.hyz φ γ m hpx hpy a.stem ha hmc.symm a.leg hzm hr hmr
  have ls := AuditTight.six_stem_link hc hxy hx hy hs φ γ m hpx hpy e he hme.symm hr hmr
  exact φ.three_kempe_ends_separate hrz hrs hsz.symm
    (endpoint' φ hmr hgr) (endpoint' φ hzm (fun h => h a.leg hla))
    (endpoint_rev φ hsm hsg) la.symm ls.symm

/-- After two arms saturate the colour capacity, exchanging from the
first arm along its stem colour and gamma preserves both root gamma
incidences, leaves the second stem unchanged and changes a gamma stem. -/
theorem saturated_swap (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : Arm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ) :
    let c := φ.colour a.stem
    let ψ := φ.kempeSwap c γ a.z
    (¬ ψ.Missing x γ) ∧ (¬ ψ.Missing y γ) ∧
    ψ.colour b.stem = φ.colour b.stem ∧
    (∀ {u : V} (e : (FanRoot G x y).Adj y u),
      φ.colour e = γ → ψ.colour e = c) := by
  classical
  dsimp only
  let c := φ.colour a.stem
  let ψ := φ.kempeSwap c γ a.z
  obtain ⟨_,_,hma,_,hslot,_⟩ := two_arm_saturation hc hxy hx hy φ γ hpx hpy a b hab ha hb
  have hla := a.colour_leg hc hxy hx hy φ γ hpx hpy ha
  have hlb := b.colour_leg hc hxy hx hy φ γ hpx hpy hb
  have hne : a.z ≠ b.z := by
    intro he
    have e : (FanRoot G x y).Adj a.z b.w := he ▸ b.leg
    have hcol : φ.colour e = γ := by simpa [e,he] using hlb
    exact φ.proper a.leg e hab (hla.trans hcol.symm)
  have hmcx : φ.Missing x c := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy c ha with h | h
    · exact h
    · exact False.elim (h a.stem rfl)
  obtain ⟨hbc,hmb⟩ := (b.slot_mem φ c).1 hslot
  have lb := AuditTight.remote_low_arm_link hc hxy hx hy (by rw [b.hz]; decide)
    b.hxw b.hxz b.hyz φ γ c hpx hpy b.stem hb hbc.symm b.leg hmb (.inl rfl) hmcx
  have hsep : ¬ (φ.twoColour c γ).Reachable x a.z :=
    φ.three_kempe_ends_separate b.hxz a.hxz hne.symm
      (endpoint' φ hmcx hpx) (endpoint' φ hmb (fun h => h b.leg hlb))
      (endpoint' φ hma (fun h => h a.leg hla)) lb.symm
  have hreach : (φ.twoColour c γ).Reachable a.z y := by
    have h1 : (φ.twoColour c γ).Adj a.z a.w := ⟨a.leg,.inr hla⟩
    have h2 : (φ.twoColour c γ).Adj y a.w := ⟨a.stem,.inl rfl⟩
    exact h1.reachable.trans h2.symm.reachable
  have hx' : ¬ ψ.Missing x γ := fun h =>
    hpx ((φ.missing_kempeSwap_of_not_reachable c γ γ a.z x (fun h => hsep h.symm)).1 h)
  have hy' : ¬ ψ.Missing y γ := by
    intro h
    have hh := (φ.missing_kempeSwap c γ γ a.z y hreach).1 h
    rw [Equiv.swap_apply_right] at hh
    exact hh a.stem rfl
  have hb' : ψ.colour b.stem = φ.colour b.stem := by
    rw [φ.kempeSwap_colour_of_reachable c γ b.stem hreach,
      Equiv.swap_apply_of_ne_of_ne hbc.symm hb]
  exact ⟨hx',hy',hb',fun e he => by
    rw [φ.kempeSwap_colour_of_reachable c γ e hreach,he,Equiv.swap_apply_right]⟩

/-- Two non-gamma remote arms exclude every six-neighbour, including
one on the gamma stem, after the protected saturated exchange. -/
theorem two_arms_no_six (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : Arm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    {s : V} (hs : G.degree s = 6) (e : (FanRoot G x y).Adj y s) : False := by
  classical
  by_cases he : φ.colour e = γ
  · obtain ⟨hx',hy',hb',hchange⟩ := saturated_swap hc hxy hx hy φ γ hpx hpy a b hab ha hb
    exact six_stem_excludes_arm hc hxy hx hy _ γ hx' hy' b (hb'.trans_ne hb)
      hs e ((hchange e he).trans_ne ha)
  · exact six_stem_excludes_arm hc hxy hx hy φ γ hpx hpy a ha hs e he

/-- If a third remote arm uses the gamma stem, two independent
saturated exchanges force its original physical leg to have two
distinct colours. -/
theorem no_gamma_third_arm (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d : Arm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    (hd : φ.colour d.stem = γ) : False := by
  classical
  have original (i j : Arm G x y) (hij : i.w ≠ j.w)
      (hi : φ.colour i.stem ≠ γ) (hj : φ.colour j.stem ≠ γ) :
      φ.colour d.leg = φ.colour i.stem := by
    let c := φ.colour i.stem
    let ψ := φ.kempeSwap c γ i.z
    obtain ⟨hx',hy',_,hchange⟩ := saturated_swap hc hxy hx hy φ γ hpx hpy i j hij hi hj
    have hnew : ψ.colour d.stem = c := hchange d.stem hd
    have hleg : ψ.colour d.leg = γ := d.colour_leg hc hxy hx hy ψ γ hx' hy' (hnew.trans_ne hi)
    have hold : φ.colour d.leg ≠ γ := by
      intro h
      exact φ.proper d.leg.symm d.stem.symm d.hyz.symm
        ((φ.symmetric d.leg).symm.trans (h.trans (hd.symm.trans (φ.symmetric d.stem))))
    by_cases h : (φ.twoColour c γ).Reachable i.z d.z
    · have hh := φ.kempeSwap_colour_of_reachable c γ d.leg h
      change ψ.colour d.leg = Equiv.swap c γ (φ.colour d.leg) at hh
      rw [hleg] at hh
      by_contra hn
      rw [Equiv.swap_apply_of_ne_of_ne hn hold] at hh
      exact hold hh.symm
    · have hh := φ.kempeSwap_colour_of_not_reachable c γ d.leg h
      exact False.elim (hold (hh.symm.trans hleg))
  exact φ.proper a.stem b.stem hab
    ((original a b hab ha hb).symm.trans (original b a hab.symm hb ha))

end Main7A2.AuditReceiver

#print axioms Main7A2.AuditReceiver.six_stem_excludes_arm
#print axioms Main7A2.AuditReceiver.saturated_swap
#print axioms Main7A2.AuditReceiver.two_arms_no_six
#print axioms Main7A2.AuditReceiver.no_gamma_third_arm
