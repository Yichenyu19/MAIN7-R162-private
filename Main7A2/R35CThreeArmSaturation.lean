import Main7A2.R35CGeneralReceiverArms
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditReceiver.General
open Main7A2.AuditReceiver
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

theorem linked_stem_swap (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : LowArm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    (hma : φ.Missing a.z (φ.colour a.stem)) (hslot : φ.colour a.stem ∈ b.slots φ) :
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
  have lb := AuditTight.remote_low_arm_link hc hxy hx hy b.hz
    b.hxw b.hxz b.hyz φ γ c hpx hpy b.stem hb hbc.symm b.leg hmb (.inl rfl) hmcx
  have hsep : ¬ (φ.twoColour c γ).Reachable x a.z :=
    φ.three_kempe_ends_separate b.hxz a.hxz hne.symm
      (NearOrbit.endpoint_of_missing_present φ hmcx hpx) (NearOrbit.endpoint_of_missing_present φ hmb (fun h => h b.leg hlb))
      (NearOrbit.endpoint_of_missing_present φ hma (fun h => h a.leg hla)) lb.symm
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



theorem three_arm_exhaustion (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d : LowArm G x y) (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ) (hd : φ.colour d.stem ≠ γ) :
    (a.slots φ).card = 2 ∧ (b.slots φ).card = 2 ∧ (d.slots φ).card = 2 ∧
      a.slots φ ∪ b.slots φ ∪ d.slots φ = (univ : Finset (Fin 7)).erase γ := by
  classical
  let A := a.slots φ
  let B := b.slots φ
  let D := d.slots φ
  let U := (univ : Finset (Fin 7)).erase γ
  have hU : U.card = 6 := by simp [U]
  have hA : A ⊆ U := a.slots_subset φ γ (a.colour_leg hc hxy hx hy φ γ hpx hpy ha)
  have hB : B ⊆ U := b.slots_subset φ γ (b.colour_leg hc hxy hx hy φ γ hpx hpy hb)
  have hD : D ⊆ U := d.slots_subset φ γ (d.colour_leg hc hxy hx hy φ γ hpx hpy hd)
  have hAB : Disjoint A B := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a b hab ha hb
  have hAD : Disjoint A D := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a d had ha hd
  have hBD : Disjoint B D := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy b d hbd hb hd
  have hUD : Disjoint (A ∪ B) D := by
    apply disjoint_left.mpr
    intro m hm hn
    rcases mem_union.mp hm with h | h
    · exact disjoint_left.mp hAD h hn
    · exact disjoint_left.mp hBD h hn
  have hs := union_subset (union_subset hA hB) hD
  have hcard := card_le_card hs
  rw [card_union_of_disjoint hUD,card_union_of_disjoint hAB,hU] at hcard
  have hca : 2 ≤ A.card := a.slot_card φ hxy
  have hcb : 2 ≤ B.card := b.slot_card φ hxy
  have hcd : 2 ≤ D.card := d.slot_card φ hxy
  have ha' : A.card = 2 := by omega
  have hb' : B.card = 2 := by omega
  have hd' : D.card = 2 := by omega
  refine ⟨ha',hb',hd',eq_of_subset_of_card_le hs ?_⟩
  rw [card_union_of_disjoint hUD,card_union_of_disjoint hAB,ha',hb',hd',hU]

/-- Four retained nonreceiver arms are impossible in the general
degree domain, even when all their remote endpoints are quartic. -/
theorem no_four_retained_arms (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d q : LowArm G x y) (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (haq : a.w ≠ q.w) (hbq : b.w ≠ q.w) (hdq : d.w ≠ q.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    (hd : φ.colour d.stem ≠ γ) (hq : φ.colour q.stem ≠ γ) : False := by
  classical
  obtain ⟨_,_,_,hu⟩ := three_arm_exhaustion hc hxy hx hy φ γ hpx hpy a b d hab had hbd ha hb hd
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (q.slots φ).card by have h := q.slot_card φ hxy; omega)
  have hmU := q.slots_subset φ γ (q.colour_leg hc hxy hx hy φ γ hpx hpy hq) hm
  rw [← hu] at hmU
  rcases mem_union.mp hmU with hmU | hmU
  · rcases mem_union.mp hmU with hmU | hmU
    · exact disjoint_left.mp (arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a q haq ha hq) hmU hm
    · exact disjoint_left.mp (arm_slots_disjoint hc hxy hx hy φ γ hpx hpy b q hbq hb hq) hmU hm
  · exact disjoint_left.mp (arm_slots_disjoint hc hxy hx hy φ γ hpx hpy d q hdq hd hq) hmU hm

/-- Each of the three saturated arms permits a protected exchange
through its own stem and the common stem. -/
theorem three_arm_swap (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d : LowArm G x y) (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ) (hd : φ.colour d.stem ≠ γ) :
    let c := φ.colour a.stem
    let ψ := φ.kempeSwap c γ a.z
    ¬ ψ.Missing x γ ∧ ¬ ψ.Missing y γ ∧
      ψ.colour b.stem = φ.colour b.stem ∧ ψ.colour d.stem = φ.colour d.stem ∧
      (∀ {u : V} (e : (FanRoot G x y).Adj y u), φ.colour e = γ → ψ.colour e = c) := by
  classical
  dsimp only
  let c := φ.colour a.stem
  let ψ := φ.kempeSwap c γ a.z
  obtain ⟨hA,_,_,hu⟩ := three_arm_exhaustion hc hxy hx hy φ γ hpx hpy a b d hab had hbd ha hb hd
  have hma : φ.Missing a.z c := by
    by_contra hn
    have hmem : c ∉ φ.retainedMissing univ a.z := by simpa [retainedMissing] using hn
    have h := φ.degree_add_fanMissing hxy a.z
    simp only [a.hxz.symm,a.hyz.symm,or_self,ite_false,Nat.add_zero] at h
    have hdeg := a.hz
    unfold LowArm.slots at hA
    rw [erase_eq_of_notMem hmem] at hA
    omega
  have hm : c ∈ a.slots φ ∪ b.slots φ ∪ d.slots φ := by rw [hu]; simp [c,ha]
  have hn : c ∉ a.slots φ := fun h => ((a.slot_mem φ c).1 h).1 rfl
  have hb_or_d : c ∈ b.slots φ ∨ c ∈ d.slots φ := by
    rcases mem_union.mp hm with h | h
    · exact .inl ((mem_union.mp h).resolve_left hn)
    · exact .inr h
  have fixed {u : V} (f : (FanRoot G x y).Adj y u)
      (hfc : φ.colour f ≠ c) (hfg : φ.colour f ≠ γ) : ψ.colour f = φ.colour f := by
    by_cases h : (φ.twoColour c γ).Reachable a.z y
    · rw [φ.kempeSwap_colour_of_reachable c γ f h,Equiv.swap_apply_of_ne_of_ne hfc hfg]
    · exact φ.kempeSwap_colour_of_not_reachable c γ f h
  have hbfix := fixed b.stem (fun h => φ.proper a.stem b.stem hab h.symm) hb
  have hdfix := fixed d.stem (fun h => φ.proper a.stem d.stem had h.symm) hd
  rcases hb_or_d with h | h
  · obtain ⟨hX,hY,_,hchange⟩ := linked_stem_swap hc hxy hx hy φ γ hpx hpy a b hab ha hb hma h
    exact ⟨hX,hY,hbfix,hdfix,hchange⟩
  · obtain ⟨hX,hY,_,hchange⟩ := linked_stem_swap hc hxy hx hy φ γ hpx hpy a d had ha hd hma h
    exact ⟨hX,hY,hbfix,hdfix,hchange⟩

end Main7A2.AuditReceiver.General
#print axioms Main7A2.AuditReceiver.General.linked_stem_swap
#print axioms Main7A2.AuditReceiver.General.three_arm_exhaustion
#print axioms Main7A2.AuditReceiver.General.no_four_retained_arms
#print axioms Main7A2.AuditReceiver.General.three_arm_swap
