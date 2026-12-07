import Main7A2.R38CThreeCleanEquality
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditReceiver.General
open Main7A2.AuditReceiver Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

/-- The original gamma stem, beyond two saturated cubic arms,
must lead to an actual receiver if it avoids the cubic root. -/
theorem r38c_two_arm_gamma_receiver (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : Arm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    {w : V} (hwx : w ≠ x) (hnx : ¬ G.Adj x w)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f = γ) :
    w ∈ ActualClean G ∨ w ∈ ActualFiveReceivers G := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hnZ,hnP⟩ := hn
  have eyw := (fanRoot_adj_iff.mp f).1
  have h7 : G.degree w = 7 := by
    let ψ := φ.kempeSwap (φ.colour a.stem) γ a.z
    obtain ⟨hX,hY,hb',hchange⟩ := saturated_swap hc hxy hx hy φ γ hpx hpy a b hab ha hb
    have hf' : ψ.colour f ≠ γ := (hchange f hf).trans_ne ha
    by_contra h
    have hcap := hc.max_degree_le w
    by_cases h5 : G.degree w ≤ 5
    · exact hf' (second_low_stem_gamma hc hxy hx hy h5 hwx ψ γ hX hY f)
    have h6 : G.degree w = 6 := by omega
    exact AuditReceiver.six_stem_excludes_arm hc hxy hx hy ψ γ hX hY b (hb'.trans_ne hb) h6 f hf'
  have hL : (lowHits G w).card ≠ 0 := fun h => hnZ (mem_filter.mpr ⟨mem_univ _,h7,h⟩)
  obtain ⟨z,hzL⟩ := card_ne_zero.mp hL
  obtain ⟨ewz,hz⟩ := (mem_lowHits G w z).1 hzL
  have hxz : x ≠ z := fun h => hnx (h ▸ ewz.symm)
  have hyz : y ≠ z := by intro h; rw [← h,hy] at hz; omega
  let g := fanRoot_adj_of_ne ewz.symm hxz.symm hyz.symm
  have original (i j : Arm G x y) (hij : i.w ≠ j.w)
      (hi : φ.colour i.stem ≠ γ) (hj : φ.colour j.stem ≠ γ) :
      φ.colour g = φ.colour i.stem := by
    let c := φ.colour i.stem
    let ψ := φ.kempeSwap c γ i.z
    obtain ⟨hX,hY,_,hchange⟩ := saturated_swap hc hxy hx hy φ γ hpx hpy i j hij hi hj
    have hf' : ψ.colour f ≠ γ := (hchange f hf).trans_ne hi
    obtain ⟨r,hr,hsingle⟩ := nonreceiver_retained_arm hc hxy hx hy h7 eyw hwx hnx hnZ hnP
      ψ γ hX hY f hf'
    have hzeq : z = r.z := by have h := hzL; rw [hsingle,mem_singleton] at h; exact h
    have hz4 : G.degree z ≤ 4 := hzeq.symm ▸ r.hz
    have hleg : ψ.colour g = γ :=
      AuditTight.remote_low_arm_colour hc hxy hx hy hz4 hwx.symm hxz hyz ψ γ hX hY f hf' g
    have hold : φ.colour g ≠ γ := by
      intro h
      exact φ.proper g.symm f.symm hyz.symm
        ((φ.symmetric g).symm.trans (h.trans (hf.symm.trans (φ.symmetric f))))
    by_cases h : (φ.twoColour c γ).Reachable i.z z
    · have hh := φ.kempeSwap_colour_of_reachable c γ g h
      change ψ.colour g = Equiv.swap c γ (φ.colour g) at hh
      rw [hleg] at hh
      by_contra hn'
      rw [Equiv.swap_apply_of_ne_of_ne hn' hold] at hh
      exact hold hh.symm
    · have hh := φ.kempeSwap_colour_of_not_reachable c γ g h
      exact False.elim (hold (hh.symm.trans hleg))
  exact φ.proper a.stem b.stem hab
    ((original a b hab ha hb).symm.trans
      (original b a hab.symm hb ha))

/-- Two receivers when private quartic supports and degree-two vertices are absent. -/
theorem r38c_two_receivers_of_no_private_four (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hn2 : ∀ v, G.degree v ≠ 2)
    (hn4 : ∀ w z, G.degree w = 7 → G.degree z = 4 → lowHits G w ≠ {z}) :
    2 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y := by
  classical
  by_contra hn
  rw [Main7A2.r35c_neighboursIn_card] at hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  let N := (G.neighborFinset y).erase x
  have hN : N.card = 6 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 hxy.symm),SimpleGraph.card_neighborFinset_eq_degree,hy]
  have data (w : V) (hw : w ∈ N) : w ≠ x ∧ G.Adj y w := by
    obtain ⟨h,h'⟩ := mem_erase.mp hw
    exact ⟨h,(G.mem_neighborFinset y w).1 h'⟩
  let stem (w : V) (hw : w ∈ N) : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne (data w hw).2.symm (data w hw).1 (data w hw).2.ne.symm).symm
  let S := N.filter (G.Adj x)
  let R := N.filter (fun w => ¬ G.Adj x w)
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwN,exw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨(data w hwN).2.ne.symm,(G.mem_neighborFinset x w).2 exw⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),SimpleGraph.card_neighborFinset_eq_degree,hx] at h
    omega
  have hpart := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + R.card = N.card at hpart
  let B := R.filter (fun w => w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G)
  let K := R.filter (fun w => ¬ (w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G))
  have hK : K.card ≤ 1 := by
    have hs : K ⊆ (ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y) := by
      intro w hw
      obtain ⟨hwR,hgood⟩ := mem_filter.mp hw
      have he := (data w (mem_filter.mp hwR).1).2
      exact mem_filter.mpr ⟨mem_union.mpr (by tauto),he⟩
    have h := card_le_card hs
    omega
  have hpartB := card_filter_add_card_filter_not (s := R) (fun w => w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G)
  change B.card + K.card = R.card at hpartB
  have hB : 3 ≤ B.card := by omega
  have noZ (w : V) (hw : w ∈ B) : w ∉ ActualClean G := (mem_filter.mp hw).2.1
  have noP (w : V) (hw : w ∈ B) : w ∉ ActualFiveReceivers G := (mem_filter.mp hw).2.2
  let goodStem (w : V) : Prop := ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ γ
  let T := B.filter goodStem
  let U := B.filter (fun w => ¬ goodStem w)
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨huR,hun⟩ := mem_filter.mp hu
    obtain ⟨hvR,hvn⟩ := mem_filter.mp hv
    have f := stem u (mem_filter.mp (mem_filter.mp huR).1).1
    have j := stem v (mem_filter.mp (mem_filter.mp hvR).1).1
    have hf : φ.colour f = γ := by by_contra h; exact hun ⟨f,h⟩
    have hj : φ.colour j = γ := by by_contra h; exact hvn ⟨j,h⟩
    by_contra h
    exact φ.proper f j h (hf.trans hj.symm)
  have hpart' := card_filter_add_card_filter_not (s := B) goodStem
  change T.card + U.card = B.card at hpart'
  have hT : 2 ≤ T.card := by omega
  let F := N.filter (fun w => G.degree w = 7)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    have he : (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x) = F := by
      ext w
      simp only [F,N,mem_filter,mem_erase]
      tauto
    rw [he,hx] at h
    omega
  have atMostOneNonfull {w u : V} (hw : w ∈ N) (hu : u ∈ N)
      (hwu : w ≠ u) (hw7 : G.degree w ≠ 7) (hu7 : G.degree u ≠ 7) : False := by
    have hsub : F ⊆ (N.erase w).erase u := by
      intro v hv
      obtain ⟨hvN,hv7⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun h => hu7 (h ▸ hv7),
        mem_erase.mpr ⟨fun h => hw7 (h ▸ hv7),hvN⟩⟩
    have he := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu.symm,hu⟩),card_erase_of_mem hw,hN] at he
    omega
  have fullT (w : V) (hw : w ∈ T) : G.degree w = 7 := by
    obtain ⟨hwR,hwstem⟩ := mem_filter.mp hw
    obtain ⟨hwN,hnx⟩ := mem_filter.mp (mem_filter.mp hwR).1
    obtain ⟨f,hf⟩ := hwstem
    by_contra hw7
    have hcap := hc.max_degree_le w
    have hw6 : G.degree w = 6 := by
      by_contra h
      exact hf (second_low_stem_gamma hc hxy hx hy (by omega) (data w hwN).1 φ γ hpx hpy f)
    obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w} : Finset V).card < T.card by simp; omega)
    have huw : u ≠ w := fun h => hun (by simp [h])
    obtain ⟨huR,hustem⟩ := mem_filter.mp hu
    obtain ⟨huN,hunx⟩ := mem_filter.mp (mem_filter.mp huR).1
    obtain ⟨j,hj⟩ := hustem
    have hu7 : G.degree u = 7 := by
      by_contra h
      exact atMostOneNonfull hwN huN huw.symm hw7 h
    obtain ⟨⟨u',z,hxu,hxz,hyz,hz,j',g⟩,he,_⟩ :=
      nonreceiver_retained_arm hc hxy hx hy hu7 (data u huN).2 (data u huN).1 hunx
        (noZ u huR) (noP u huR) φ γ hpx hpy j hj
    dsimp at he
    subst u'
    let a : LowArm G x y := ⟨u,z,hxu,hxz,hyz,hz,j',g⟩
    exact six_stem_excludes_arm hc hxy hx hy φ γ hpx hpy a hj hw6 f hf
  have arm_at (w : V) (hw : w ∈ T) :
      ∃ a : Arm G x y, a.w = w ∧ φ.colour a.stem ≠ γ := by
    obtain ⟨hwR,hwstem⟩ := mem_filter.mp hw
    obtain ⟨hwN,hnx⟩ := mem_filter.mp (mem_filter.mp hwR).1
    obtain ⟨f,hf⟩ := hwstem
    obtain ⟨⟨w',z,hxw,hxz,hyz,hz,f',g⟩,he,hsingle⟩ :=
      nonreceiver_retained_arm hc hxy hx hy (fullT w hw) (data w hwN).2 (data w hwN).1 hnx
        (noZ w hwR) (noP w hwR) φ γ hpx hpy f hf
    dsimp at he
    subst w'
    have hz3 : G.degree z = 3 := by
      have hm := critical_min_degree_two G hc z
      have hn := hn2 z
      have hn' : G.degree z ≠ 4 := fun h => hn4 w z (fullT w hw) h hsingle
      omega
    exact ⟨⟨w,z,hxw,hxz,hyz,hz3,f',g⟩,rfl,hf⟩
  obtain ⟨a',haT⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b',hbT,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a'} : Finset V).card < T.card by simp; omega)
  have hba : b' ≠ a' := fun h => hbn (by simp [h])
  obtain ⟨a,haW,ha⟩ := arm_at a' haT
  obtain ⟨b,hbW,hb⟩ := arm_at b' hbT
  have hab : a.w ≠ b.w := by rw [haW,hbW]; exact hba.symm
  have hTle : T.card ≤ 2 := by
    by_contra h
    obtain ⟨d',hdT,hdn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a',b'} : Finset V).card < T.card by rw [card_pair hba.symm]; omega)
    have hda : d' ≠ a' := fun h => hdn (by simp [h])
    have hdb : d' ≠ b' := fun h => hdn (by simp [h])
    obtain ⟨d,hdW,hd⟩ := arm_at d' hdT
    have had : a.w ≠ d.w := by rw [haW,hdW]; exact hda.symm
    have hbd : b.w ≠ d.w := by rw [hbW,hdW]; exact hdb.symm
    exact no_three_non_gamma hc hxy hx hy φ γ hpx hpy a b d hab had hbd ha hb hd
  obtain ⟨w,hwB,hwn⟩ := exists_mem_notMem_of_card_lt_card (show T.card < B.card by omega)
  obtain ⟨hwR,hnZ,hnP⟩ := mem_filter.mp hwB
  obtain ⟨hwN,hnx⟩ := mem_filter.mp hwR
  have f := stem w hwN
  have hf : φ.colour f = γ := by
    by_contra h
    exact hwn (mem_filter.mpr ⟨hwB,⟨f,h⟩⟩)
  exact (r38c_two_arm_gamma_receiver hc hxy hx hy φ γ hpx hpy a b hab ha hb
    (data w hwN).1 hnx f hf).elim hnZ hnP

end Main7A2.AuditReceiver.General
#print axioms Main7A2.AuditReceiver.General.r38c_two_arm_gamma_receiver
#print axioms Main7A2.AuditReceiver.General.r38c_two_receivers_of_no_private_four
