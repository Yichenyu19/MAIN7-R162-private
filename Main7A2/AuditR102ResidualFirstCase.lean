import Main7A2.AuditR102ResidualBudget
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem common_pair (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ) (hj : φ.colour P.j ∈ commonPresent φ) :
    commonPresent φ = {φ.colour P.l,φ.colour P.j} := by
  have hcard := commonPresent_card hc P.root.edge φ
  rw [P.root.dx,P.root.dy] at hcard
  have hne := φ.proper P.l P.j P.hvh.symm
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hl
    · exact hj
  · rw [card_pair hne]
    omega

theorem recolour_six_obstruction (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {m : Fin 7} (hmy : φ.Missing y m) (hmh : φ.Missing h m)
    (hg : φ.colour P.g ≠ m) (hk : φ.colour P.k ≠ m) : False := by
  classical
  obtain ⟨ψ,hcol,hkeep,_,_,_⟩ := recolour_edge_exact φ P.l hmy hmh
  have hmx : ¬ φ.Missing x m := fun hm => hc.no_seven_colour ⟨φ.restoreEdge m hm hmy⟩
  obtain ⟨r,e,he⟩ := φ.exists_colour_of_not_missing hmx
  have hx' : ¬ ψ.Missing x m := by
    intro hm
    exact hm e ((hkeep e (quartic_pair_ne P.root.edge.ne P.root.hx.symm)).trans he)
  have hy' : ¬ ψ.Missing y m := fun hm => hm P.l hcol
  have hmR : m ∈ commonPresent ψ := mem_filter.mpr ⟨mem_univ _,hx',hy'⟩
  have hG := hkeep P.g (quartic_pair_ne P.ew.ne.symm P.hwh)
  have hK := hkeep P.k (quartic_pair_ne P.ev.ne.symm P.hvh)
  obtain ⟨_,hn⟩ := P.force_six hc ψ hmR (hG.trans_ne hg) (.inl (hK.trans_ne hk))
  exact hn hcol

/-- In the residual common-six case with the retained arm using
the other common colour, the six leaf cannot miss a five-root
vacancy. No assumption about the third support's other neighbours. -/
theorem first_case_no_y_missing (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.j)
    {m : Fin 7} (hm : φ.Missing y m) : ¬ φ.Missing h m := by
  intro hh
  have hne := φ.proper P.j P.l P.hvh
  have hk := P.force_other_arm hc φ hl rfl (hg.trans_ne hne)
  exact P.recolour_six_obstruction hc φ hm hh
    (hg.trans_ne (hm P.j)) (hk.trans_ne (hm P.l))

/-- A missing colour of the common six leaf is the opposite common
colour. An outside exchange transfers a six-root vacancy into
the already excluded five-root vacancy case. -/
theorem first_case_missing (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.j) :
    φ.Missing h (φ.colour P.j) := by
  classical
  obtain ⟨d,hd⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm φ
  have hhd : φ.Missing h d := by
    have he : d ∈ φ.retainedMissing univ h := by rw [hd]; simp
    exact (mem_filter.mp he).2
  have hdy := P.first_case_no_y_missing hc φ hl hj hg (m := d)
  have hdx : ¬ φ.Missing x d := by
    intro hdx
    have hcount := φ.degree_add_fanMissing P.root.edge y
    simp only [P.root.dy,or_true,ite_true] at hcount
    obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hmy := (mem_filter.mp hm).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc P.root.edge φ P.root.hx P.root.eh.ne.symm
      hdx hmy (.inl hhd)
    let ψ := φ.kempeSwap d m h
    have hR := common_palette_swap_outside hc P.root.edge φ h
      (fun hh => (mem_filter.mp hh).2.1 hdx) (fun hh => (mem_filter.mp hh).2.2 hmy)
    have hl' : ψ.colour P.l ∈ commonPresent ψ := by
      rw [hR,φ.kempeSwap_colour_of_not_reachable d m P.l hsep]
      exact hl
    have hj' : ψ.colour P.j ∈ commonPresent ψ := by
      rw [hR,φ.kempeSwap_colour_of_not_reachable d m P.j hsep]
      exact hj
    have hgR : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hj
    have hg' : ψ.colour P.g = ψ.colour P.j := by
      rw [outside_swap_common_edge_fixed hc P.root.edge φ hdx hmy h P.g hgR,
        φ.kempeSwap_colour_of_not_reachable d m P.j hsep,hg]
    have hm' := (φ.missing_kempeSwap_of_not_reachable d m m h y hsep).2 hmy
    have hh' : ψ.Missing h m :=
      (φ.missing_kempeSwap d m m h h SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hhd)
    exact P.first_case_no_y_missing hc ψ hl' hj' hg' hm' hh'
  have hdR : d ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hdx,fun hm => hdy hm hhd⟩
  rw [P.common_pair hc φ hl hj,mem_insert,mem_singleton] at hdR
  exact (hdR.resolve_left (fun he => hhd P.l.symm ((φ.symmetric P.l.symm).trans he.symm))) ▸ hhd

theorem first_case_six_lock (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.j)
    (ha : φ.colour P.a ∉ commonPresent φ)
    {m : Fin 7} (hmy : φ.Missing y m) :
    (φ.twoColour m (φ.colour P.j)).Reachable h y := by
  classical
  by_contra hn
  let t := φ.colour P.j
  let ψ := φ.kempeSwap m t h
  have hht := P.first_case_missing hc φ hl hj hg
  have hR := common_outside_swap_preserve hc P.root.edge φ hj (.inr rfl) hmy hn
  have hl' : ψ.colour P.l ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m t P.l hn]
    exact hl
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m t P.j hn]
    exact hj
  have ha' : ψ.colour P.a ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m t P.a hn]
    exact ha
  have hg' : ψ.colour P.g = φ.colour P.g := by
    by_contra hne
    by_cases hr : (φ.twoColour m t).Reachable h w
    · have hcol : ψ.colour P.g = m := by
        rw [φ.kempeSwap_colour_of_reachable m t P.g hr,hg]
        exact Equiv.swap_apply_right m t
      have h := five_six_strong_arm_common hc P.root.edge P.root.dx P.root.dy P.hwx.symm
        P.hzx.symm P.hzy.symm P.dz ψ P.a P.g ha'
      rw [hcol,hR] at h
      exact (mem_filter.mp h).2.2 hmy
    · exact hne (φ.kempeSwap_colour_of_not_reachable m t P.g hr)
  have hgh : ψ.colour P.g = ψ.colour P.j := by
    rw [hg',φ.kempeSwap_colour_of_not_reachable m t P.j hn,hg]
  have hmy' := (φ.missing_kempeSwap_of_not_reachable m t m h y hn).2 hmy
  have hhm : ψ.Missing h m :=
    (φ.missing_kempeSwap m t m h h SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hht)
  exact P.first_case_no_y_missing hc ψ hl' hj' hgh hmy' hhm

/-- First residual branch is impossible: the retained arm cannot
use the common colour of the other strong stem. -/
theorem first_case_impossible (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (ha : φ.colour P.a ∉ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.j) : False := by
  classical
  have hht := P.first_case_missing hc φ hl hj hg
  have hlink {m : Fin 7} (hmy : φ.Missing y m) (hmz : φ.Missing z m) : False := by
    have hhm : ¬ φ.Missing h m := P.first_case_no_y_missing hc φ hl hj hg hmy
    have hhz : h ≠ z := by
      intro he
      have hh := P.root.dh
      rw [he] at hh
      have := P.dz
      omega
    have h1 := P.first_case_six_lock hc φ hl hj hg ha hmy
    have h2 := five_six_strong_leg_link_y hc P.root.edge P.root.dx P.root.dy
      P.hwx.symm P.hzx.symm P.hzy.symm P.dz φ P.a P.g ha hmy
    rw [hg] at h2
    exact φ.three_kempe_ends_separate P.root.eh.ne P.hzy.symm hhz
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hj).2.2)
      (NearOrbit.endpoint_of_present_missing φ hhm hht)
      (NearOrbit.endpoint_of_missing_present φ hmz (fun hh => hh P.g.symm ((φ.symmetric P.g.symm).trans hg)))
      h1.symm h2.symm
  by_cases hex : ∃ m, φ.Missing y m ∧ φ.Missing z m
  · obtain ⟨m,hm,hz⟩ := hex
    exact hlink hm hz
  have hn : ∃ n, φ.Missing x n ∧ φ.Missing z n := by
    by_contra hnone
    have hsub : φ.retainedMissing univ z ⊆ (commonPresent φ).erase (φ.colour P.j) := by
      intro d hd
      have hm := (mem_filter.mp hd).2
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,fun hx => hnone ⟨d,hx,hm⟩,
        fun hy => hex ⟨d,hy,hm⟩⟩⟩
      intro he
      exact hm P.g.symm ((φ.symmetric P.g.symm).trans (hg.trans he.symm))
    have hcnt := φ.degree_add_fanMissing P.root.edge z
    simp only [P.hzx,P.hzy,or_self,ite_false,Nat.add_zero] at hcnt
    have hcard := commonPresent_card hc P.root.edge φ
    rw [P.root.dx,P.root.dy] at hcard
    have hh := card_le_card hsub
    rw [card_erase_of_mem hj] at hh
    have := P.dz
    omega
  obtain ⟨n,hnx,hnz⟩ := hn
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmy := (mem_filter.mp hm).2
  obtain ⟨ψ,hX,hY,hkeep,hfix,_,_,hz'⟩ := quartic_exterior_swap hc P.root.edge P.hzx P.hzy
    φ hnx hmy (.inl hnz)
  have hR : commonPresent ψ = commonPresent φ := by
    ext c
    simp only [commonPresent,mem_filter,mem_univ,true_and]
    rw [hX c,hY c]
  have hl' : ψ.colour P.l ∈ commonPresent ψ := by rw [hR,hkeep P.l]; exact hl
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by rw [hR,hkeep P.j]; exact hj
  have ha' : ψ.colour P.a ∉ commonPresent ψ := by rw [hR,hkeep P.a]; exact ha
  have hg' : ψ.colour P.g = ψ.colour P.j := by
    have hG : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hj
    rw [hfix P.g (fun he => (mem_filter.mp hG).2.1 (he.symm ▸ hnx))
      (fun he => (mem_filter.mp hG).2.2 (he.symm ▸ hmy)),hkeep P.j,hg]
  have hmy' := (hY m).2 hmy
  have hmz' := hz'.2 hnz
  have hht' := P.first_case_missing hc ψ hl' hj' hg'
  have h1 := P.first_case_six_lock hc ψ hl' hj' hg' ha' hmy'
  have h2 := five_six_strong_leg_link_y hc P.root.edge P.root.dx P.root.dy
    P.hwx.symm P.hzx.symm P.hzy.symm P.dz ψ P.a P.g ha' hmy'
  rw [hg'] at h2
  have hhz : h ≠ z := by
    intro he
    have hh := P.root.dh
    rw [he] at hh
    have := P.dz
    omega
  exact ψ.three_kempe_ends_separate P.root.eh.ne P.hzy.symm hhz
    (NearOrbit.endpoint_of_missing_present ψ hmy' (mem_filter.mp hj').2.2)
    (NearOrbit.endpoint_of_present_missing ψ (P.first_case_no_y_missing hc ψ hl' hj' hg' hmy') hht')
    (NearOrbit.endpoint_of_missing_present ψ hmz' (fun hh => hh P.g.symm ((ψ.symmetric P.g.symm).trans hg')))
    h1.symm h2.symm

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.common_pair
#print axioms Main7A2.AuditSpecial.ResidualArms.recolour_six_obstruction
#print axioms Main7A2.AuditSpecial.ResidualArms.first_case_no_y_missing
#print axioms Main7A2.AuditSpecial.ResidualArms.first_case_missing
#print axioms Main7A2.AuditSpecial.ResidualArms.first_case_six_lock
#print axioms Main7A2.AuditSpecial.ResidualArms.first_case_impossible
