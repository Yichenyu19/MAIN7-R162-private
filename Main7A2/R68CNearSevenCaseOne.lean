import Main7A2.R68CNearSevenArmNormalize
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

theorem common_arm_end_present (hG : ¬ HasKColouring G 7)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y) (hty : t ≠ y) (ht0 : t ≠ z0)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (h0 : T.col.Missing z0 T.gamma)
    (hf : T.col.colour f = T.gamma) (hg : T.col.Missing y (T.col.colour g)) :
    ¬ T.col.Missing t T.gamma := by
  intro ht
  let b := T.col.colour g
  have hbg : b ≠ T.gamma := fun h => T.py (h ▸ hg)
  have hbf : b ≠ T.col.colour f0 := fun h => hg f0 h.symm
  have h0b : ¬ T.col.Missing z0 b := fun h =>
    hbg (stem_missing_only R hG T hz0x hz0y f0 hf0 h)
  have htb : ¬ T.col.Missing t b := fun h => h g.symm (T.col.symmetric g.symm)
  have hl := stem_link R hG T hz0x hz0y f0 hf0 h0 hbg hbf (.inr rfl) hg
  have h1 : (T.col.twoColour T.gamma b).Adj y z := ⟨f,.inl hf⟩
  have h2 : (T.col.twoColour T.gamma b).Adj z t := ⟨g,.inr rfl⟩
  exact T.col.three_kempe_ends_separate hz0y.symm hty.symm ht0.symm
    (endpoint_of_present_missing T.col T.py hg)
    (endpoint_of_missing_present T.col h0 h0b)
    (endpoint_of_missing_present T.col ht htb) hl.symm (h1.reachable.trans h2.reachable)

/-- CLMZ Case 1.1, second subcase: the other stem is common.
Use the protected centre vacancy and the same real component
twice, once for presence and once for the contradiction. -/
theorem noncommon_low_common_impossible (hG : ¬ HasKColouring G 7)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (htx : t ≠ x) (hty : t ≠ y)
    (h0 : G.degree z0 < 7) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) : False := by
  classical
  have hz5 := stem_degree R hG T hz0x hz0y f0 hf0
  have ht0 : t ≠ z0 := fun h => by rw [h] at ht; omega
  have hc := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hc
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham := (mem_filter.mp ha).2
  have h0γ : T.col.Missing z0 T.gamma :=
    stem_missing_only R hG T hz0x hz0y f0 hf0 ham ▸ ham
  obtain ⟨S,hS,hbS⟩ := centre_arm R hG T htx hty ht f g hf
  obtain ⟨U,m,hU,hmy,hmt,hgU⟩ := other_centre_vacancy R hG S htx hty ht g hbS
  have hTU := protected_trans hS hU
  have hf0U : U.col.colour f0 ≠ U.gamma := by rw [hTU.2.2.2.1 f0,hTU.1]; exact hf0
  have hfU : U.col.colour f = U.gamma := by rw [hTU.2.2.2.1 f,hTU.1]; exact hf
  have h0U : U.col.Missing z0 U.gamma :=
    hTU.1.symm ▸ hTU.2.2.2.2.2 z0 h0γ
  have hbU : U.col.Missing y (U.col.colour g) := hgU.symm ▸ (hU.2.2.1 _).2 hbS
  have htU := common_arm_end_present R hG U hz0x hz0y hty ht0 f0 f g hf0U h0U hfU hbU
  have hbg : U.col.colour g ≠ U.gamma := fun h => U.py (h ▸ hbU)
  have hbm : U.col.colour g ≠ m := fun h =>
    hmt g.symm ((U.col.symmetric g.symm).trans h)
  obtain ⟨W,hW,htW,hstar,hfix,_,h0W⟩ :=
    common_swap_protected R hG U hz0x hz0y hty ht0 f0 hf0U h0U hmy hmt htU
  have hf0W : W.col.colour f0 ≠ W.gamma := by rw [hstar f0,hW]; exact hf0U
  have hfW : W.col.colour f = W.gamma := by rw [hstar f,hW]; exact hfU
  have h0W' : W.col.Missing z0 W.gamma := hW.symm ▸ h0W
  have hbW : W.col.Missing y (W.col.colour g) := by
    rw [hfix g hbg hbm]
    intro v e he
    exact hbU e ((hstar e).symm.trans he)
  exact (common_arm_end_present R hG W hz0x hz0y hty ht0 f0 f g hf0W h0W' hfW hbW)
    (hW.symm ▸ htW)

/-- The whole nonfull-neighbour case of the seven-colour instance
of CLMZ Lemma 2.11, with no additional colouring assumptions. -/
theorem extra_nonfull_good (hF : EdgeMinimalObstruction G 7)
    (hcap : ∀ v, G.degree v ≤ 7)
    {z0 : V} (e0 : G.Adj y z0) (hz0x : z0 ≠ x) (h0 : G.degree z0 < 7) :
    3 ≤ (GoodSevenSlots G y x).card := by
  classical
  obtain ⟨φ⟩ := hF.colour_delete_edge R.edge
  obtain ⟨γ,hγ⟩ := AuditGeneralPalette.near_common_unique hF.uncolourable R.edge
    (by rw [R.dx,R.dy]) φ
  have hmem : γ ∈ AuditGeneralPalette.commonPresent φ := by rw [hγ]; simp
  let T : Table G x y := ⟨φ,γ,(mem_filter.mp hmem).2.1,(mem_filter.mp hmem).2.2⟩
  let A := ((G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x))
  have hA : 3 ≤ A.card := by
    have h := hF.vizing_adjacency hcap R.edge.symm
    change 8 ≤ G.degree x + A.card at h
    have hdx := R.dx
    omega
  have hsub : A ⊆ GoodSevenSlots G y x := by
    intro z hz
    obtain ⟨hzN,hz6,hzx⟩ := mem_filter.mp hz
    have ez := (G.mem_neighborFinset y z).1 hzN
    have hzz0 : z ≠ z0 := fun h => by rw [h] at hz6; omega
    refine mem_filter.mpr ⟨hzN,hzx,hz6,?_⟩
    intro t hty htx ezt
    by_contra h
    have ht : G.degree t ≤ 5 := by omega
    let f0 : (FanRoot G x y).Adj y z0 :=
      (fanRoot_adj_of_ne e0.symm hz0x e0.ne.symm).symm
    let f : (FanRoot G x y).Adj y z :=
      (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
    let g : (FanRoot G x y).Adj z t :=
      (fanRoot_adj_of_ne ezt.symm htx hty).symm
    by_cases hf0 : T.col.colour f0 = T.gamma
    · exact common_low_stem_impossible R hF.uncolourable T hz0x e0.ne.symm hzx htx hty
        hzz0 h0 ht f0 f g hf0
    · by_cases hf : T.col.colour f = T.gamma
      · exact noncommon_low_common_impossible R hF.uncolourable T hz0x e0.ne.symm htx hty h0 ht f0 f g hf0 hf
      · exact noncommon_low_noncommon_impossible R hF.uncolourable T hz0x e0.ne.symm hzx htx hty h0 ht f0 f g hf0 hf
  exact hA.trans (card_le_card hsub)

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.common_arm_end_present
#print axioms Main7A2.AuditSpecial.NearSeven.noncommon_low_common_impossible
#print axioms Main7A2.AuditSpecial.NearSeven.extra_nonfull_good
