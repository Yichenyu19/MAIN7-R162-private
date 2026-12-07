import Main7A2.R73CFiveFiveOdd
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With three five-owners and a complete five-element full class,
only the single six-vertex and one paired edge can survive the
already verified stronger six-load bound. -/
theorem r73c_three_five_clique_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=3)
    (hodd : Odd (Fintype.card V))
    (hclique : ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r) :
    (degreeClass G 6).card=1 ∧ (PairedFive G).card=2 ∧
      edgesBetween G (degreeClass G 5) (degreeClass G 6)=2 := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  let K := edgesBetween G W W
  change A.card=3 at ha
  have hQ := r72c_full_class_count hc hS hmin
  change Q.card=A.card+2 at hQ
  have hQc : Q.card=5 := by omega
  have hgood := r68c_nearGoodFiveFive_proved hc
  obtain ⟨hD,heven⟩ := r64c_paired_five_incidence hc hS hmin hgood
  change edgesBetween G A A=(D.card:ℤ) at hD
  obtain ⟨l,hl⟩ := heven
  change D.card=l+l at hl
  have hDA := card_le_card (show D ⊆ A from filter_subset _ _)
  have hrows := r72c_clique_full_rows hclique
  have hQQ : edgesBetween G Q Q=20 := by
    unfold edgesBetween
    calc
      _ = ∑ _q ∈ Q, (4:ℤ) := by
        apply sum_congr rfl
        intro q hq
        have h := hrows q hq
        change neighboursIn G Q q=(Q.card:ℤ)-1 at h
        omega
      _ = _ := by simp [hQc]
  have hqI := r72c_layer_incidence hc hmin 7
  change edgesBetween G Q A+edgesBetween G Q W+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
  rw [edgesBetween_comm G Q A,edgesBetween_comm G Q W,hQQ] at hqI
  change edgesBetween G A Q+I+20=7*(Q.card:ℤ) at hqI
  have hA := r72c_layer_incidence hc hmin 5
  change edgesBetween G A A+J+edgesBetween G A Q=5*(A.card:ℤ) at hA
  have hW := r72c_layer_incidence hc hmin 6
  change edgesBetween G W A+K+I=6*(W.card:ℤ) at hW
  rw [edgesBetween_comm G W A] at hW
  change J+K+I=6*(W.card:ℤ) at hW
  have hi := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ)+(R.card:ℤ)≤I at hi
  have hj := (r63c_min_five_joint_load hc hS hmin hgood).1
  change J≤2*(R.card:ℤ) at hj
  have hr := card_le_card (show R ⊆ W from filter_subset _ _)
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have ho := r57c_min_five_order hc hS hmin
  change Fintype.card V=2*A.card+2+W.card at ho
  obtain ⟨k,hk⟩ := hodd
  have hw : W.card=1 := by omega
  have hWW : K=0 := by
    unfold K edgesBetween
    apply sum_eq_zero
    intro s hs
    have h := r77_nin_self_le (G := G) W hs
    have h' := SixSupport.nin_nonneg G W s
    omega
  change W.card=1 ∧ D.card=2 ∧ J=2
  omega

/-- The remaining paired case would force both endpoints to avoid
the sole six-vertex, contradicting the exact two-edge incidence. -/
theorem r73c_three_five_clique_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=3)
    (hodd : Odd (Fintype.card V))
    (hclique : ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r) : False := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  let J := edgesBetween G A W
  obtain ⟨hw,hd,hJ⟩ := r73c_three_five_clique_profile hc hS hmin ha hodd hclique
  change A.card=3 at ha
  change W.card=1 at hw
  change D.card=2 at hd
  change J=2 at hJ
  have hQc : Q.card=5 := by have h := r72c_full_class_count hc hS hmin; change Q.card=A.card+2 at h; omega
  obtain ⟨f,hf⟩ := card_pos.mp (show 0<W.card by omega)
  have hf6 := (mem_degreeClass G f 6).1 hf
  have hW : W={f} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hf) (by simp [hw])).symm
  have hJf : neighboursIn G A f=2 := by
    have h := hJ
    change edgesBetween G A W=2 at h
    rw [edgesBetween_comm G A W,hW] at h
    simpa [edgesBetween] using h
  have hfW : neighboursIn G W f=0 := by
    have h := r77_nin_self_le (G := G) W hf
    have h' := SixSupport.nin_nonneg G W f
    omega
  have hp := r57c_min_five_partition hc hmin f
  change neighboursIn G A f+neighboursIn G W f+neighboursIn G Q f=(G.degree f:ℤ) at hp
  have hfQ : neighboursIn G Q f=4 := by omega
  have hmissing : (Q \ Q.filter (G.Adj f)).card=1 := by
    rw [card_sdiff_of_subset (filter_subset _ _),hQc]
    rw [r35c_neighboursIn_card] at hfQ
    omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(Q \ Q.filter (G.Adj f)).card by omega)
  have hqQ := (mem_sdiff.mp hq).1
  have hq7 := (mem_degreeClass G q 7).1 hqQ
  have hqf : ¬ G.Adj q f := fun e => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hqQ,e.symm⟩)
  have hqW : neighboursIn G W q=0 := by
    rw [hW,r35c_neighboursIn_card]
    simp [hqf]
  have hqq := r72c_clique_full_rows hclique q hqQ
  change neighboursIn G Q q=(Q.card:ℤ)-1 at hqq
  have hqpart := r57c_min_five_partition hc hmin q
  change neighboursIn G A q+neighboursIn G W q+neighboursIn G Q q=(G.degree q:ℤ) at hqpart
  have hqA : neighboursIn G A q=3 := by omega
  have hqAll : A.filter (G.Adj q)=A := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [r35c_neighboursIn_card] at hqA; omega)
  have hqL : lowHits G q=A := by rw [r60c_lowHits_eq_five_filter hmin]; exact hqAll
  have hgood := r68c_nearGoodFiveFive_proved hc
  have hDA : D ⊆ A := filter_subset _ _
  have havoid (v : V) (hv : v ∈ D) : neighboursIn G W v=0 := by
    obtain ⟨hvA,u,ev,hu⟩ := mem_filter.mp hv
    change v ∈ A at hvA
    have hv5 := (mem_degreeClass G v 5).1 hvA
    have hqF : q ∈ fullNeighbours G v :=
      (mem_fullNeighbours G v q).2 ⟨(mem_filter.mp (hqAll.symm ▸ hvA)).2.symm,hq7⟩
    let B := GoodPairSlots G u v
    have hB := hgood u v ev.symm hu hv5
    change 3≤B.card at hB
    have hnot : q ∉ B := by
      intro h
      have hs := (mem_filter.mp h).2
      rw [hqL] at hs
      have hh := card_le_card hs
      rw [card_pair ev.ne.symm] at hh
      omega
    have hs : B ⊆ (fullNeighbours G v).erase q := by
      intro w hw
      exact mem_erase.mpr ⟨fun h => hnot (h ▸ hw),(mem_filter.mp hw).1⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem hqF] at hh
    have hvQ : 4≤neighboursIn G Q v := by
      rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
      omega
    have hvApos : 1≤neighboursIn G A v := by
      rw [r35c_neighboursIn_card]
      have h := card_pos.mpr (show (A.filter (G.Adj v)).Nonempty from
        ⟨u,mem_filter.mpr ⟨(mem_degreeClass G u 5).2 hu,ev⟩⟩)
      omega
    have hvpart := r57c_min_five_partition hc hmin v
    change neighboursIn G A v+neighboursIn G W v+neighboursIn G Q v=(G.degree v:ℤ) at hvpart
    have hnn := SixSupport.nin_nonneg G W v
    omega
  have hsub : A.filter (G.Adj f) ⊆ A \ D := by
    intro v hv
    obtain ⟨hvA,e⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨hvA,?_⟩
    intro hvD
    have hh := havoid v hvD
    rw [r35c_neighboursIn_card] at hh
    have hpos := card_pos.mpr (show (W.filter (G.Adj v)).Nonempty from ⟨f,mem_filter.mpr ⟨hf,e.symm⟩⟩)
    omega
  have hh := card_le_card hsub
  have hrem := card_sdiff_add_card_eq_card hDA
  rw [r35c_neighboursIn_card] at hJf
  omega

theorem r73c_odd_high_exists (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hodd : Odd (Fintype.card V)) :
    ∃ q, HighFiveContact G q := by
  have ha := r72c_five_count_ge_two hc hS hmin
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have ho := r57c_min_five_order hc hS hmin
  have ha5 : (degreeClass G 5).card≤5 := by omega
  by_cases h2 : (degreeClass G 5).card=2
  · exact (r72c_two_five_odd_profile hc hS hmin h2 hodd).2.2
  by_cases h3 : (degreeClass G 5).card=3
  · rcases r72c_three_fives_high_or_clique hc hS hmin h3 with h | h
    · exact h
    · exact False.elim (r73c_three_five_clique_impossible hc hS hmin h3 hodd h)
  by_cases h4 : (degreeClass G 5).card=4
  · exact r73c_four_five_high hc hS hmin h4 hodd
  exact False.elim (r73c_five_five_odd_impossible hc hS hmin (by omega) hodd)

end Main7A2
#print axioms Main7A2.r73c_three_five_clique_profile
#print axioms Main7A2.r73c_three_five_clique_impossible
#print axioms Main7A2.r73c_odd_high_exists
