import Main7A2.FiveDonorSeparation

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable def fiveDonors : Finset V := by
  classical
  exact (donorSet G).filter (fun d => (allParentHits G d).card = 5)

theorem mem_fiveDonors (d : V) :
    d ∈ fiveDonors G ↔ d ∈ donorSet G ∧ (allParentHits G d).card = 5 := by
  classical
  simp only [fiveDonors, Finset.mem_filter]

theorem parentHits_count (d : V) :
    Main7.neighboursIn G (parentSet G) d = ((allParentHits G d).card : ℤ) := by
  rw [allParentHits_eq_filter]
  unfold Main7.neighboursIn
  rw [← Finset.sum_filter]
  simp

theorem fiveDonors_eq_filter :
    fiveDonors G = (donorSet G).filter (fun d => Main7.neighboursIn G (parentSet G) d = 5) := by
  classical
  ext d
  rw [mem_fiveDonors, Finset.mem_filter, parentHits_count]
  constructor
  · rintro ⟨hD,h5⟩
    exact ⟨hD,by exact_mod_cast h5⟩
  · rintro ⟨hD,h5⟩
    exact ⟨hD,by exact_mod_cast h5⟩

theorem parent_donor_count (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {p : V} (hp : p ∈ parentSet G) :
    ((donorSet G).filter (G.Adj p)).card = 6 := by
  have h := parent_has_six_donors G hc independent hp
  have he : Main7.neighboursIn G (donorSet G) p =
      (((donorSet G).filter (G.Adj p)).card : ℤ) := by
    unfold Main7.neighboursIn
    rw [← Finset.sum_filter]
    simp
  rw [he] at h
  exact_mod_cast h

theorem parent_sees_five_donor (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hlow : (donorSet G).card - (fiveDonors G).card ≤ 4)
    {p : V} (hp : p ∈ parentSet G) :
    ∃ d ∈ fiveDonors G, G.Adj p d := by
  classical
  have h6 := parent_donor_count G hc independent hp
  have hsub : fiveDonors G ⊆ donorSet G := by
    intro d hd
    exact ((mem_fiveDonors G d).1 hd).1
  by_contra h
  have hs : (donorSet G).filter (G.Adj p) ⊆ donorSet G \ fiveDonors G := by
    intro d hd
    obtain ⟨hd,hpd⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_sdiff.mpr ⟨hd,fun hm => h ⟨d,hm,hpd⟩⟩
  have hle := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hsub,h6] at hle
  omega

/-- A five-parent donor at either parent of a single terminal forces
at least five distinct actual degree-two vertices. -/
theorem five_donor_forces_five_terminals (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hlow : (donorSet G).card - (fiveDonors G).card ≤ 4)
    {d x i j : V} (hd : d ∈ donorSet G) (P : FiveDonorPattern G d x i j) :
    5 ≤ (twoSet G).card := by
  classical
  obtain ⟨a,ha,hda⟩ := ((mem_metTerminals G d x).1 P.met_x).2
  have hx := P.met_degree P.met_x
  let L := legsOfTwo G hx ha
  have hp : L.second ∈ parentSet G := (mem_parentSet G _).2 ⟨x,hx,L.e₂⟩
  obtain ⟨e,he,hae⟩ := parent_sees_five_donor G hc independent hlow hp
  obtain ⟨heD,he5⟩ := (mem_fiveDonors G e).1 he
  obtain ⟨y,k,l,Q⟩ := five_donor_pattern G hc (cross e heD) (kite e heD) he5
  obtain ⟨hi,hj⟩ := opposite_five_avoids_pair G hc P Q
    (cross d hd) (kite d hd) (cross e heD) (kite e heD) L hda hae.symm
  have heSub : metTerminals G e ⊆ twoSet G := by
    intro v hv
    exact (mem_twoSet G v).2 ((mem_metTerminals G e v).1 hv).1
  have hiT : i ∈ twoSet G := (mem_twoSet G i).2 (P.met_degree P.met_i)
  have hjT : j ∈ twoSet G := (mem_twoSet G j).2 (P.met_degree P.met_j)
  have hsub : insert i (insert j (metTerminals G e)) ⊆ twoSet G := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hiT
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hjT
      · exact heSub hv
  have hni : i ∉ insert j (metTerminals G e) := by simp [P.ij,hi]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hni, Finset.card_insert_of_notMem hj, Q.met_card] at hle
  omega

theorem two_terminal_count_eq_five_of_ge_three (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    (ht : 3 ≤ (twoSet G).card) :
    (twoSet G).card = 5 ∧ (donorSet G).card = 12 ∧ fiveDonors G = donorSet G := by
  classical
  have hT := Finset.card_pos.mp (show 0 < (twoSet G).card by omega)
  have h := physical_donor_window G hc independent hT cross kite hcharge
  dsimp at h
  rw [← fiveDonors_eq_filter G] at h
  obtain ⟨hlo,hhi,hq,hlow,hfinal⟩ := h
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (fiveDonors G).card by omega)
  obtain ⟨hdD,hd5⟩ := (mem_fiveDonors G d).1 hd
  obtain ⟨x,i,j,P⟩ := five_donor_pattern G hc (cross d hdD) (kite d hdD) hd5
  have h5 := five_donor_forces_five_terminals G hc independent cross kite (by omega) hdD P
  have ht5 : (twoSet G).card = 5 := by omega
  obtain ⟨hn,hq⟩ := hfinal ht5
  refine ⟨ht5,hn,Finset.eq_of_subset_of_card_le ?_ (by omega)⟩
  intro e he
  exact ((mem_fiveDonors G e).1 he).1

end Main7A2
