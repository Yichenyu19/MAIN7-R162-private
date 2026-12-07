import Main7A2.R34CFiveBadSlots
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three retained bad supports cannot include a C centre:
their disjoint root-link sets would occupy at least seven of six colours. -/
theorem five_five_three_bad_no_C (hc : SevenCritical G)
    {x y w u v : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hw : w ∈ fullNeighbours G y) (hu : u ∈ fullNeighbours G y)
    (hv : v ∈ fullNeighbours G y)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hwbad : w ∉ GoodFiveSlots G y) (hubad : u ∉ GoodFiveSlots G y)
    (hvbad : v ∉ GoodFiveSlots G y) (hwC : w ∈ clmzC G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj y u)
    (l : (FanRoot G x y).Adj y v)
    (hf : φ.colour f ≠ γ) (hj : φ.colour j ≠ γ) (hl : φ.colour l ≠ γ) : False := by
  classical
  obtain ⟨z,g,L,hxz,hyz,hg,hL,hdataL⟩ :=
    five_five_bad_retained_slots hc e hx hy hw hwbad φ γ hpx hpy f hf
  obtain ⟨t,k,M,hxt,hyt,hk,hM,hdataM⟩ :=
    five_five_bad_retained_slots hc e hx hy hu hubad φ γ hpx hpy j hj
  obtain ⟨a,b,N,hxa,hya,hb,hN,hdataN⟩ :=
    five_five_bad_retained_slots hc e hx hy hv hvbad φ γ hpx hpy l hl
  have hL3 : 3 ≤ L.card := by simpa [hwC] using hL
  have hM2 : 2 ≤ M.card := by split_ifs at hM <;> omega
  have hN2 : 2 ≤ N.card := by split_ifs at hN <;> omega
  have hLM := five_five_slot_disjoint hc e hx hy φ γ hpx hpy
    hwu hxz hyz hxt hyt g k hg hk L M hdataL hdataM
  have hLN := five_five_slot_disjoint hc e hx hy φ γ hpx hpy
    hwv hxz hyz hxa hya g b hg hb L N hdataL hdataN
  have hMN := five_five_slot_disjoint hc e hx hy φ γ hpx hpy
    huv hxt hyt hxa hya k b hk hb M N hdataM hdataN
  have hU : Disjoint (L ∪ M) N := by
    apply disjoint_left.mpr
    intro m hm hn
    rcases mem_union.mp hm with hm | hm
    · exact disjoint_left.mp hLN hm hn
    · exact disjoint_left.mp hMN hm hn
  let P := (univ : Finset (Fin 7)).erase γ
  have hsub : L ∪ M ∪ N ⊆ P := by
    intro m hm
    have hn : m ≠ γ := by
      rcases mem_union.mp hm with hm | hm
      · rcases mem_union.mp hm with hm | hm
        · exact (hdataL m hm).2.1
        · exact (hdataM m hm).2.1
      · exact (hdataN m hm).2.1
    exact mem_erase.mpr ⟨hn,mem_univ _⟩
  have hcard := card_le_card hsub
  have hp : P.card = 6 := by simp [P]
  rw [card_union_of_disjoint hU,card_union_of_disjoint hLM,hp] at hcard
  omega

/-- If all three full stems survive, the original strong weighted
capacity is already sufficient, without the two-clean or AllC5 premise. -/
theorem five_five_three_retained_capacity (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hret : ∀ w ∈ fullNeighbours G y, ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ γ) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  by_cases hg : 0 < (GoodFiveSlots G y).card
  · omega
  have hbad (w : V) : w ∉ GoodFiveSlots G y := by
    intro hw
    exact hg (card_pos.mpr ⟨w,hw⟩)
  have hnC (w : V) (hw : w ∈ fullNeighbours G y) : w ∉ clmzC G := by
    intro hwC
    obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w} : Finset V).card < (fullNeighbours G y).card by simp [hF])
    have huw : u ≠ w := fun h => hun (by simp [h])
    obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w,u} : Finset V).card < (fullNeighbours G y).card by rw [card_pair huw.symm,hF]; decide)
    have hvw : v ≠ w := fun h => hvn (by simp [h])
    have hvu : v ≠ u := fun h => hvn (by simp [h])
    obtain ⟨f,hf⟩ := hret w hw
    obtain ⟨j,hj⟩ := hret u hu
    obtain ⟨l,hl⟩ := hret v hv
    exact five_five_three_bad_no_C hc e hx hy hw hu hv huw.symm hvw.symm hvu.symm
      (hbad w) (hbad u) (hbad v) hwC φ γ hpx hpy f j l hf hj hl
  have hsub : fullNeighbours G y ⊆ MidFiveSlots G y := by
    intro w hw
    obtain ⟨f,hf⟩ := hret w hw
    have hw7 := ((mem_fullNeighbours G y w).1 hw).2
    have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
    have hle := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ γ hpx hpy f hf
    have hgt : 2 < (lowHits G w).card := by
      by_contra hn
      exact hbad w (mem_filter.mpr ⟨hw,by omega,hnC w hw⟩)
    exact mem_filter.mpr ⟨hw,by omega,hnC w hw⟩
  have hcard := card_le_card hsub
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_three_bad_no_C
#print axioms Main7A2.AuditSpecial.five_five_three_retained_capacity
