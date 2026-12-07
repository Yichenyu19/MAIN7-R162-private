import Main7A2.AuditR79R66VacancyRouting
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

theorem mem_active {z c : Fin 7} (h : T.OneSlot z) :
    c ∈ T.N z ∪ T.M ↔ c ≠ z ∧ c ≠ T.b s := by
  rw [mem_union,T.mem_N,T.mem_M]
  constructor
  · rintro (h' | h')
    · exact ⟨h'.2.1,h'.2.2⟩
    · exact ⟨fun he => h' (he.symm ▸ h.zmem),fun he => h' (he.symm ▸ h.rho)⟩
  · intro h'
    by_cases hc : c ∈ T.U
    · exact .inl ⟨hc,h'.1,h'.2⟩
    · exact .inr hc

theorem vacant_card {z : Fin 7} (h : T.OneSlot z) :
    ((univ : Finset (Fin 7)) \ T.Vpal).card = 2 := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.rightCard]

theorem active_vacancy (ey : G.Adj y s) {z : Fin 7} (h : T.OneSlot z) :
    ∃ c ∈ T.N z ∪ T.M, c ∉ T.Vpal := by
  classical
  let F := (univ : Finset (Fin 7)) \ T.Vpal
  have hF : F.card = 2 := T.vacant_card h
  obtain ⟨c,hc,hcz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z}:Finset (Fin 7)).card < F.card by simp [hF])
  have hcV := (mem_sdiff.mp hc).2
  exact ⟨c,(T.mem_active h).2 ⟨fun he => hcz (by simp [he]),
    fun he => hcV (he.symm ▸ T.b_mem_V ey)⟩,hcV⟩

theorem free_active (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z c : Fin 7} (h : T.OneSlot z)
    (hca : c ∈ T.N z ∪ T.M) :
    ∃ S : DoubleStarTable G x y s, T.Routed z (T.N z ∪ T.M) S ∧
      S.OneSlot z ∧ c ∉ S.Vpal :=
  T.route_vacancy hc ex ey hind h (subset_refl _) (subset_refl _)
    (card_pos.mp (by rw [T.N_card h]; decide))
    (card_pos.mp (by rw [T.M_card h]; decide)) hca (T.active_vacancy ey h)

/-- Any specified L-colour can be installed at ys. This is an
actual root pivot after routing a vacancy, not a palette assumption. -/
theorem set_rho (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z d : Fin 7} (h : T.OneSlot z)
    (hdU : d ∈ T.U) (hdz : d ≠ z) :
    ∃ S : DoubleStarTable G x y s, T.Stable z S ∧ S.OneSlot z ∧
      S.b s = d ∧ (∀ v, G.Adj y v → T.b v = z → S.b v = z) := by
  classical
  by_cases hd : d = T.b s
  · exact ⟨T,T.stable_refl z,h,hd.symm,fun _ _ he => he⟩
  have hdN := T.mem_N.mpr ⟨hdU,hdz,hd⟩
  obtain ⟨S,hr,hs,hfree⟩ := T.free_active hc ex ey hind h (mem_union_left T.M hdN)
  obtain ⟨R,hst,hR,hrho,hfix,_⟩ := S.pivot ey hs (hr.1.U_eq.symm ▸ hdU) hdz hfree
  refine ⟨R,hr.1.trans hst,hR,hrho,?_⟩
  intro v ev hv
  have hvne : v ≠ s := fun he => h.rho_ne (he ▸ hv)
  have hkeep := hr.2.2.1 v ev (by rw [hv,T.mem_active h]; simp)
  exact (hfix v ev hvne).trans (hkeep.trans hv)

/-- With z occupied, both vacancies belong to the active positions.
The other vacancy can be routed to any M-position while a stays
vacant in N. -/
theorem reserve_N_free_M (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z a m : Fin 7} (h : T.OneSlot z)
    (hzV : z ∈ T.Vpal) (ha : a ∈ T.N z) (haV : a ∉ T.Vpal)
    (hm : m ∈ T.M) :
    ∃ S : DoubleStarTable G x y s, T.Routed z ((T.N z).erase a ∪ T.M) S ∧
      S.OneSlot z ∧ a ∉ S.Vpal ∧ m ∉ S.Vpal := by
  classical
  let F := (univ : Finset (Fin 7)) \ T.Vpal
  have hF : F.card = 2 := T.vacant_card h
  obtain ⟨v,hv,hva⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < F.card by simp [hF])
  have hvV := (mem_sdiff.mp hv).2
  have hvr : v ≠ T.b s := fun he => hvV (he.symm ▸ T.b_mem_V ey)
  have hvz : v ≠ z := fun he => hvV (he.symm ▸ hzV)
  have hvan : v ≠ a := fun he => hva (by simp [he])
  have hvA : v ∈ (T.N z).erase a ∪ T.M := by
    rcases mem_union.mp ((T.mem_active h).2 ⟨hvz,hvr⟩) with hvN | hvM
    · exact mem_union_left _ (mem_erase.mpr ⟨hvan,hvN⟩)
    · exact mem_union_right _ hvM
  have hN : ((T.N z).erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha,T.N_card h]; decide)
  obtain ⟨S,hr,hs,hfree⟩ := T.route_vacancy hc ex ey hind h (erase_subset _ _) (subset_refl _)
    hN (card_pos.mp (by rw [T.M_card h]; decide)) (mem_union_right _ hm) ⟨v,hvA,hvV⟩
  have haM : a ∉ T.M := fun he => (T.mem_M.mp he) (T.mem_N.mp ha).1
  have hnot : a ∉ (T.N z).erase a ∪ T.M := by simp [haM]
  exact ⟨S,hr,hs,fun he => haV ((hr.2.2.2 a hnot).1 he),hfree⟩

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.active_vacancy
#print axioms Main7A2.AuditSpecial.DoubleStarTable.set_rho
#print axioms Main7A2.AuditSpecial.DoubleStarTable.reserve_N_free_M
