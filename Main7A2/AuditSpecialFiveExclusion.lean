import Main7A2.AuditSpecialFiveSwitch

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem endpointL {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem endpointR {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hb f hf).elim


/-- A protected cross exchange at z, with the second low endpoint
missing both exchanged colours, leaves its missing beta intact. -/
theorem special_remote_exchange (hc : SevenCritical G) {x y s z w : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hxz : x ≠ z) (hyz : y ≠ z) (hsz : s ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β a : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (hsa : φ.Missing s a) (haβ : a ≠ β) (haγ : a ≠ γ)
    (hzβ : φ.Missing z β) (hza : ¬ φ.Missing z a)
    (g : (FanRoot G x y).Adj z w) (hga : φ.colour g ≠ a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ¬ ψ.Missing x γ ∧ ¬ ψ.Missing y γ ∧ ψ.Missing y β ∧ ψ.Missing s β ∧
      ¬ ψ.Missing z β ∧ ψ.colour g = φ.colour g := by
  classical
  have hycard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hycard
  have hyone : (φ.retainedMissing univ y).card ≤ 1 := by omega
  have hya : ¬ φ.Missing y a := by
    intro h
    exact haβ (Finset.card_le_one.mp hyone a (by simp [retainedMissing,h])
      β (by simp [retainedMissing,hβ]))
  have hxa := (root_coverage hc hxy hx hy φ γ hpx hpy a haγ).resolve_right hya
  have hxβ : ¬ φ.Missing x β := fun h => hc.no_seven_colour ⟨φ.restoreEdge β h hβ⟩
  have hlink : (φ.twoColour a β).Reachable x y := by
    by_contra hn
    let ρ := φ.kempeSwap a β y
    have hx' : ρ.Missing x a :=
      (φ.missing_kempeSwap_of_not_reachable a β a y x (fun h => hn h.symm)).2 hxa
    have hy' : ρ.Missing y a :=
      (φ.missing_kempeSwap a β a y y SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_left]; exact hβ)
    exact hc.no_seven_colour ⟨ρ.restoreEdge a hx' hy'⟩
  have hssep := φ.three_kempe_ends_separate hxy.ne hxz hyz
    (endpointL φ hxa hxβ) (endpointR φ hya hβ) (endpointR φ hza hzβ) hlink
  have hnx : ¬ (φ.twoColour a β).Reachable z x := fun h => hssep h.symm
  have hny : ¬ (φ.twoColour a β).Reachable z y := fun h => hnx (h.trans hlink.symm)
  let H := φ.twoColour a β
  have hclosed {v : V} (h : Relation.ReflTransGen H.Adj s v) : v = s := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      subst_vars
      rcases e with ⟨f,hf | hf⟩
      · exact (hsa f hf).elim
      · exact (hsβ f hf).elim
  have hns : ¬ H.Reachable z s := fun h => hsz (hclosed
    ((H.reachable_iff_reflTransGen s z).1 h.symm)).symm
  let ψ := φ.kempeSwap a β z
  refine ⟨ψ,?_,?_,?_,?_,?_,?_⟩
  · exact fun h => hpx ((φ.missing_kempeSwap_of_not_reachable a β γ z x hnx).1 h)
  · exact fun h => hpy ((φ.missing_kempeSwap_of_not_reachable a β γ z y hny).1 h)
  · exact (φ.missing_kempeSwap_of_not_reachable a β β z y hny).2 hβ
  · exact (φ.missing_kempeSwap_of_not_reachable a β β z s hns).2 hsβ
  · intro h
    have hh := (φ.missing_kempeSwap a β β z z SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_right] at hh
    exact hza hh
  · rw [φ.kempeSwap_colour_of_reachable a β g SimpleGraph.Reachable.rfl,
      Equiv.swap_apply_of_ne_of_ne hga (fun h => hzβ g h)]

/-- The two extra missing colours of a degree-at-most-four second
endpoint give a legal exchange at the remote five endpoint. -/
theorem special_no_five_normalized (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 4) (hsx : s ≠ x)
    (hz : G.degree z = 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hzβ : φ.Missing z β) : False := by
  classical
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hβγ : β ≠ γ := fun h => hpy (h ▸ hβ)
  let A := (φ.retainedMissing univ s).erase β
  let B := (φ.retainedMissing univ z).erase β
  have hsM := φ.degree_add_fanMissing hxy s
  have hzM := φ.degree_add_fanMissing hxy z
  simp only [hsx,e.ne.symm,or_self,ite_false,Nat.add_zero] at hsM
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero,hz] at hzM
  have hA : 2 ≤ A.card := by
    unfold A
    rw [card_erase_of_mem (show β ∈ φ.retainedMissing univ s by simp [retainedMissing,hsβ])]
    omega
  have hB : B.card = 1 := by
    unfold B
    rw [card_erase_of_mem (show β ∈ φ.retainedMissing univ z by simp [retainedMissing,hzβ])]
    omega
  have data (a : Fin 7) (ha : a ∈ A) : a ≠ β ∧ a ≠ γ ∧ φ.Missing s a := by
    obtain ⟨hn,hm⟩ := mem_erase.mp ha
    have hh : φ.Missing s a := (mem_filter.mp hm).2
    exact ⟨hn,fun h => hh e.symm ((φ.symmetric e).symm.trans (he.trans h.symm)),hh⟩
  obtain ⟨a,ha,hza,hga⟩ : ∃ a ∈ A, ¬ φ.Missing z a ∧ φ.colour g ≠ a := by
    by_cases hg : φ.colour g = γ
    · obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show B.card < A.card by omega)
      have hdata := data a ha
      exact ⟨a,ha,fun h => hn (mem_erase.mpr ⟨hdata.1,by simp [retainedMissing,h]⟩),
        fun h => hdata.2.1 (h.symm.trans hg)⟩
    · have hzg : φ.Missing z γ := by
        by_contra hn
        exact hg (AuditTight.remote_present_arm_colour_le_five hc hxy hx hy (by omega)
          hxw hxz hyz φ γ hpx hpy f hf g hn)
      have hγB : γ ∈ B := mem_erase.mpr ⟨hβγ.symm,by simp [retainedMissing,hzg]⟩
      have hB' : B = {γ} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hγB)
        simp [hB]
      obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show ({φ.colour g} : Finset (Fin 7)).card < A.card by simp; omega)
      have hdata := data a ha
      refine ⟨a,ha,?_,?_⟩
      · intro h
        have hm : a ∈ B := mem_erase.mpr ⟨hdata.1,by simp [retainedMissing,h]⟩
        rw [hB',mem_singleton] at hm
        exact hdata.2.1 hm
      · intro h
        exact hn (mem_singleton.mpr h.symm)
  obtain ⟨haβ,haγ,hsa⟩ := data a ha
  obtain ⟨ψ,hx',hy',hyβ,hsβ',hzβ',hg'⟩ :=
    special_remote_exchange hc hxy hx hy hxz hyz hsz φ γ β a hpx hpy
      hβ hsβ hsa haβ haγ hzβ hza g hga
  have hleg := special_beta_present_leg hc hxy hx hy (by omega) hsx (by omega)
    hxw hxz hyz hsz hws ψ γ β hx' hy' hyβ hsβ' e f g hzβ'
  exact hzβ g (hg'.symm.trans hleg)

/-- No remote vertex of degree at most five is possible when the
second low neighbour has degree at most four. -/
theorem special_no_remote_le_five (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 4) (hsx : s ≠ x)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s) (e : G.Adj y s) (f : G.Adj y w) (g : G.Adj z w) : False := by
  classical
  by_cases hz4 : G.degree z ≤ 4
  · exact special_no_remote_le_four hc hxy hx hy (by omega) hsx hz4 hxw hxz hyz hws e f g
  have hz5 : G.degree z = 5 := by omega
  have hsz : s ≠ z := by intro h; rw [h,hz5] at hs; omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have e' := (fanRoot_adj_of_ne e.symm hsx e.ne.symm).symm
  have f' := (fanRoot_adj_of_ne f.symm hxw.symm f.ne.symm).symm
  have g' := fanRoot_adj_of_ne g hxz.symm hyz.symm
  have hcard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨β,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨ψ,hx',hy',hyβ,hsβ⟩ := special_normalize_beta hc hxy hx hy (by omega) hsx
    φ γ β hpx hpy (mem_filter.mp hb).2 e'
  by_cases hzβ : ψ.Missing z β
  · exact special_no_five_normalized hc hxy hx hy hs hsx hz5 hxw hxz hyz hws
      ψ γ β hx' hy' hyβ hsβ e' f' g' hzβ
  have hleg := special_beta_present_leg hc hxy hx hy (by omega) hsx hz hxw hxz hyz hsz hws
    ψ γ β hx' hy' hyβ hsβ e' f' g' hzβ
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx ψ γ hx' hy' e'
  have hf : ψ.colour f' ≠ γ := fun h => ψ.proper f' e' hws (h.trans he.symm)
  have hzg : ψ.Missing z γ := by
    by_contra h
    have hg := AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz
      ψ γ hx' hy' f' hf g' h
    exact hyβ e' (he.trans (hg.symm.trans hleg))
  obtain ⟨ρ,hxρ,hyρ,hyγ,hsγ,hM,_,_⟩ :=
    special_swap_common hc hxy hx hy (by omega) hsx ψ γ β hx' hy' hyβ hsβ e'
  exact special_no_five_normalized hc hxy hx hy hs hsx hz5 hxw hxz hyz hws
    ρ β γ hxρ hyρ hyγ hsγ e' f' g' ((hM z hyz.symm hsz.symm γ).2 hzg)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.special_remote_exchange
#print axioms Main7A2.AuditSpecial.special_no_five_normalized
#print axioms Main7A2.AuditSpecial.special_no_remote_le_five
