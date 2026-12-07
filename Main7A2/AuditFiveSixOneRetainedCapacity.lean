import Main7A2.AuditFiveSixOneRetainedLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One retained six stem forces the remote low leg to use the
other common colour, with no assumption on its initial missing set. -/
theorem five_six_one_retained_leg_ne (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    {γ : Fin 7} (hsg : φ.Missing s γ) :
    φ.colour g ≠ γ := by
  classical
  intro hg
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsg
  have hzg : ¬ φ.Missing z γ := fun h => h g.symm ((φ.symmetric g).symm.trans hg)
  have hcard := commonPresent_card hc e φ
  have hR2 : (commonPresent φ).card = 2 := by omega
  have hzcard := φ.degree_add_fanMissing e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hzcard
  have herase : ((commonPresent φ).erase γ).card = 1 := by
    rw [card_erase_of_mem hγR,hR2]
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ((commonPresent φ).erase γ).card < (φ.retainedMissing univ z).card by omega)
  have hzm := (mem_filter.mp hm).2
  have hmout : m ∉ commonPresent φ := by
    intro h
    exact hn (mem_erase.mpr ⟨fun he => hzg (he ▸ hzm),h⟩)
  by_cases hmy : φ.Missing y m
  · exact five_six_one_retained_leg_ne_of_missing_y hc e hx hy hxw hxz hyz hz hs hsx
      φ f g l hf hl hsg hmy hzm hg
  have hmx : φ.Missing x m := by
    by_contra hn
    exact hmout (mem_filter.mpr ⟨mem_univ _,hn,hmy⟩)
  have hycard := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hycard
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hby := (mem_filter.mp hb).2
  have hbout : b ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hby
  have hxb : ¬ φ.Missing x b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b h hby⟩
  have hlink := φ.reachable_missing_of_uncolourable hc.no_seven_colour m b hmx hby
  have hsep : ¬ (φ.twoColour m b).Reachable x z := by
    by_cases hzb : φ.Missing z b
    · intro h
      exact hxz (NearOrbit.isolated_of_two_missing φ hzm hzb h.symm)
    · exact φ.three_kempe_ends_separate e.ne hxz hyz
        (NearOrbit.endpoint_of_missing_present φ hmx hxb)
        (NearOrbit.endpoint_of_present_missing φ hmy hby)
        (NearOrbit.endpoint_of_missing_present φ hzm hzb) hlink
  let ψ := φ.kempeSwap m b x
  have hR : commonPresent ψ = commonPresent φ := common_palette_swap_outside hc e φ x hmout hbout
  have hf' : ψ.colour f ∉ commonPresent ψ :=
    outside_swap_keeps_outside hc e φ x hmout hbout f hf
  have hl' : ψ.colour l ∉ commonPresent ψ :=
    outside_swap_keeps_outside hc e φ x hmout hbout l hl
  have hmy' : ψ.Missing y m :=
    (φ.missing_kempeSwap m b m x y hlink).2 (by rw [Equiv.swap_apply_left]; exact hby)
  have hzm' : ψ.Missing z m :=
    (φ.missing_kempeSwap_of_not_reachable m b m x z hsep).2 hzm
  have hg' : ψ.colour g = γ := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_not_reachable m b g.symm hsep,
      ← φ.symmetric g,hg]
  have hsg' : ψ.Missing s γ := by
    by_cases h : (φ.twoColour m b).Reachable x s
    · apply (φ.missing_kempeSwap m b γ x s h).2
      have hgm : γ ≠ m := fun he => hmout (he ▸ hγR)
      have hgb : γ ≠ b := fun he => hbout (he ▸ hγR)
      rw [Equiv.swap_apply_of_ne_of_ne hgm hgb]
      exact hsg
    · exact (φ.missing_kempeSwap_of_not_reachable m b γ x s h).2 hsg
  exact five_six_one_retained_leg_ne_of_missing_y hc e hx hy hxw hxz hyz hz hs hsx
    ψ f g l hf' hl' hsg' hmy' hzm' hg'

/-- In the presence of one retained six stem, every retained
support has at most one remote low neighbour (excluding roots). -/
theorem five_six_one_retained_support_card (hc : SevenCritical G)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hyw : y ≠ w) (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ) :
    (lowHits G w).card ≤ 2 := by
  classical
  obtain ⟨γ,hγ⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsg : φ.Missing s γ := by
    have h : γ ∈ φ.retainedMissing univ s := by rw [hγ]; simp
    exact (mem_filter.mp h).2
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsg
  have hcard := commonPresent_card hc e φ
  have hR2 : (commonPresent φ).card = 2 := by omega
  let L := (lowHits G w).erase y
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,haL⟩ := mem_erase.mp ha
    obtain ⟨hby,hbL⟩ := mem_erase.mp hb
    obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 haL
    obtain ⟨eb,db⟩ := (mem_lowHits G w b).1 hbL
    have hxa : x ≠ a := by intro h; rw [← h,hx] at da; omega
    have hxb : x ≠ b := by intro h; rw [← h,hx] at db; omega
    have ga := fanRoot_adj_of_ne ea hxw.symm hyw.symm
    have gb := fanRoot_adj_of_ne eb hxw.symm hyw.symm
    have haR := five_six_one_retained_six_no_double_arm hc e hx hy hxw hxa hay.symm da hs hsx
      φ f ga l hf hl
    have hbR := five_six_one_retained_six_no_double_arm hc e hx hy hxw hxb hby.symm db hs hsx
      φ f gb l hf hl
    have hane := five_six_one_retained_leg_ne hc e hx hy hxw hxa hay.symm da hs hsx
      φ f ga l hf hl hsg
    have hbne := five_six_one_retained_leg_ne hc e hx hy hxw hxb hby.symm db hs hsx
      φ f gb l hf hl hsg
    have h1 : φ.colour ga ∈ (commonPresent φ).erase γ := mem_erase.mpr ⟨hane,haR⟩
    have h2 : φ.colour gb ∈ (commonPresent φ).erase γ := mem_erase.mpr ⟨hbne,hbR⟩
    have hc1 : ((commonPresent φ).erase γ).card ≤ 1 := by
      rw [card_erase_of_mem hγR,hR2]
    by_contra hn
    exact φ.proper ga gb hn (card_le_one.mp hc1 _ h1 _ h2)
  have hmem : y ∈ lowHits G w :=
    (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by omega⟩
  have h := card_erase_add_one hmem
  change L.card + 1 = (lowHits G w).card at h
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_one_retained_leg_ne
#print axioms Main7A2.AuditSpecial.five_six_one_retained_support_card
