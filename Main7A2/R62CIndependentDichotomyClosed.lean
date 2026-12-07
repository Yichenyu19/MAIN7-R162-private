import Main7A2.R62CSaturatedPrivatePair
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The exceptional order fifteen is impossible by actual saturated
pair restoration (or the already verified K4,5 exclusion). -/
theorem r62c_independent_six_one_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (ha : (degreeClass G 5).card = 6) (hw : (degreeClass G 6).card = 1)
    (hz : (ActualClean G).card = 0) : False := by
  classical
  obtain ⟨s,t,T,B,hs,hB,hT,hT4,hB4,_,hAdj,hfull,_,_⟩ :=
    r61c_six_one_exact_supports hc hS hmin hind ha hw hz
  have hT5 : T ⊆ degreeClass G 5 := by
    rw [hT,r60c_lowHits_eq_five_filter hmin]
    exact filter_subset _ _
  have h5 (v : V) (hv : v ∈ T) : G.degree v = 5 := (mem_degreeClass G v 5).1 (hT5 hv)
  have hprivate (v : V) (hv : v ∈ T) :
      ∃ p, p ∉ B ∧ G.neighborFinset v = insert p B := by
    have hsub : B ⊆ G.neighborFinset v := fun w hw => (G.mem_neighborFinset v w).2 (hAdj v hv w hw)
    have hcard : (G.neighborFinset v \ B).card = 1 := by
      rw [card_sdiff_of_subset hsub,SimpleGraph.card_neighborFinset_eq_degree,h5 v hv,hB4]
    obtain ⟨p,hp⟩ := card_eq_one.mp hcard
    have hp' : p ∈ G.neighborFinset v \ B := by rw [hp]; simp
    refine ⟨p,(mem_sdiff.mp hp').2,?_⟩
    ext w
    constructor
    · intro h
      by_cases hB : w ∈ B
      · exact mem_insert_of_mem hB
      · have he : w ∈ G.neighborFinset v \ B := mem_sdiff.mpr ⟨h,hB⟩
        rw [hp,mem_singleton] at he
        simp [he]
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact (mem_sdiff.mp hp').1
      · exact hsub h
  have hpair : ∃ x ∈ T, ∃ y ∈ T, G.neighborFinset x ≠ G.neighborFinset y := by
    by_contra hn
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    let F := G.neighborFinset x
    have hF5 : F.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree,h5 x hx]
    have hF7 : F ⊆ degreeClass G 7 := fun v hv =>
      (mem_degreeClass G v 7).2 (hfull x hx v ((G.mem_neighborFinset x v).1 hv))
    apply r56c_no_K45 hc T hT5 F hF7 hT4 hF5
    intro v hv w hwm
    have he : G.neighborFinset v = F := by
      by_contra h
      exact hn ⟨v,hv,x,hx,h⟩
    exact (G.mem_neighborFinset v w).1 (he.symm ▸ hwm)
  obtain ⟨x,hx,y,hy,hneq⟩ := hpair
  have hxy : x ≠ y := fun h => hneq (by rw [h])
  obtain ⟨p,hp,hxp⟩ := hprivate x hx
  obtain ⟨q,hq,hyq⟩ := hprivate y hy
  have hpq : p ≠ q := fun h => hneq (by rw [hxp,hyq,h])
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset V).card < T.card by rw [card_pair hxy,hT4]; decide)
  have hax : a ≠ x := fun h => han (by simp [h])
  have hay : a ≠ y := fun h => han (by simp [h])
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,a}:Finset V).card < T.card by
      have h := card_insert_le x ({y,a}:Finset V)
      rw [card_pair hay.symm] at h
      omega)
  have hbx : b ≠ x := fun h => hbn (by simp [h])
  have hby : b ≠ y := fun h => hbn (by simp [h])
  have hba : b ≠ a := fun h => hbn (by simp [h])
  obtain ⟨r,hr,hrn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s}:Finset V).card < B.card by simp [hB4])
  have hrs : r ≠ s := fun h => hrn (by simp [h])
  let mk (v : V) (hv : v ∈ B) : FiveSaturation G v x y a b :=
    r55c_saturation_of_four ((mem_degreeClass G v 7).1 (hB hv))
      (h5 x hx) (h5 y hy) (h5 a ha) (h5 b hb)
      (hAdj x hx v hv).symm (hAdj y hy v hv).symm (hAdj a ha v hv).symm
      (hAdj b hb v hv).symm hxy.symm hax hbx hay.symm hby.symm hba.symm
  have hAll (v : V) (hv : v ∈ insert p (insert q B)) : G.degree v = 7 := by
    rcases mem_insert.mp hv with rfl | hv
    · exact hfull x hx v ((G.mem_neighborFinset x v).1 (by rw [hxp]; simp))
    · rcases mem_insert.mp hv with rfl | hv
      · exact hfull y hy v ((G.mem_neighborFinset y v).1 (by rw [hyq]; simp))
      · exact (mem_degreeClass G v 7).1 (hB hv)
  exact r62c_saturated_private_pair_exclusion hc (mk s hs) (mk r hr) hrs hxy
    (hind x y (h5 x hx) (h5 y hy)) (h5 y hy) hs hp hq hpq hxp hyq hAll

/-- Full independent minimum-five dichotomy in the fixed A2 statement. -/
theorem r62c_independent_min_five_dichotomy (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    Fintype.card V ≤ 14 ∨ (degreeClass G 6).card = 0 := by
  rcases r60c_independent_dichotomy_except_one hc hS hmin hind with h | h | ⟨ha,hw,hz,_⟩
  · exact .inl h
  · exact .inr h
  · exact False.elim (r62c_independent_six_one_impossible hc hS hmin hind ha hw hz)

theorem r62c_independent_odd_order_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (hodd : ¬ Even (Fintype.card V)) : Fintype.card V ≤ 13 := by
  have hn := r57c_min_five_order hc hS hmin
  rcases r62c_independent_min_five_dichotomy hc hS hmin hind with h | h
  · by_contra h'
    have he : Fintype.card V = 14 := by omega
    exact hodd (by rw [he]; decide)
  · exfalso
    apply hodd
    refine ⟨(degreeClass G 5).card+1,?_⟩
    omega

end Main7A2
#print axioms Main7A2.r62c_independent_six_one_impossible
#print axioms Main7A2.r62c_independent_min_five_dichotomy
#print axioms Main7A2.r62c_independent_odd_order_bound
