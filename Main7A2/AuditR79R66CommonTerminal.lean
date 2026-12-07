import Main7A2.AuditR79R66TerminalRestore
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- A root pivot away from a specified label, preserving the
distinguished z-token (and its absence) at every nonroot row. -/
theorem rho_away (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z a : Fin 7} (h : T.OneSlot z) :
    ∃ S : DoubleStarTable G x y s, T.Stable z S ∧ S.OneSlot z ∧
      S.b s ≠ a ∧ (∀ v, G.Adj y v → (S.b v = z ↔ T.b v = z)) := by
  classical
  by_cases hr : T.b s = a
  · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (T.N z).card by rw [T.N_card h]; decide)
    obtain ⟨R,hr',hR,hfree⟩ := T.free_active hc ex ey hind h (mem_union_left T.M hd)
    obtain ⟨S,hst,hS,hrho,hfix,hpal⟩ := R.pivot ey hR
      (hr'.1.U_eq.symm ▸ (T.mem_N.mp hd).1) (T.mem_N.mp hd).2.1 hfree
    have hzout : z ∉ T.N z ∪ T.M := fun he => (T.mem_active h).1 he |>.1 rfl
    have hziff (v : W) (ev : G.Adj y v) : R.b v = z ↔ T.b v = z := by
      constructor
      · intro he
        have hzV : z ∈ T.Vpal := (hr'.2.2.2 z hzout).1 (he ▸ R.b_mem_V ev)
        obtain ⟨w,ew,hw⟩ := T.V_row hzV
        have hw' := hr'.2.2.1 w ew (by rwa [hw])
        have hvw : v = w := by
          by_contra hn
          exact R.b_inj v w ev ew hn (he.trans (hw'.trans hw).symm)
        simpa [hvw] using hw
      · intro he
        exact (hr'.2.2.1 v ev (by rwa [he])).trans he
    refine ⟨S,hr'.1.trans hst,hS,hrho ▸ (hr ▸ (T.mem_N.mp hd).2.2),?_⟩
    intro v ev
    by_cases hv : v = s
    · subst v
      rw [hrho]
      exact iff_of_false (T.mem_N.mp hd).2.1 h.rho_ne
    · rw [hfix v ev hv]
      exact hziff v ev
  · exact ⟨T,T.stable_refl z,h,hr,fun _ _ => Iff.rfl⟩

/-- Move a specified actual y-token whose label is not z or rho
to M, while keeping rho and all x-labels fixed. -/
theorem head_to_M (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj y p) (hps : p ≠ s) (hpz : T.b p ≠ z) :
    ∃ S : DoubleStarTable G x y s, T.Routed z (T.N z ∪ T.M) S ∧
      S.OneSlot z ∧ S.b p ∈ S.M := by
  classical
  by_cases hM : T.b p ∈ T.M
  · exact ⟨T,T.routed_refl z _,h,hM⟩
  let n := T.b p
  have hnr : n ≠ T.b s := T.b_inj p s ep ey hps
  have hnU : n ∈ T.U := by
    by_contra hn
    exact hM (T.mem_M.mpr hn)
  have hnN : n ∈ T.N z := T.mem_N.mpr ⟨hnU,hpz,hnr⟩
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < T.M.card by rw [T.M_card h]; decide)
  obtain ⟨v,hv,hvV⟩ := T.active_vacancy ey h
  have hvn : v ≠ n := fun he => hvV (he.symm ▸ T.b_mem_V ep)
  have hv' : v ∈ (T.N z).erase n ∪ T.M := by
    rcases mem_union.mp hv with h' | h'
    · exact mem_union_left _ (mem_erase.mpr ⟨hvn,h'⟩)
    · exact mem_union_right _ h'
  have hN : ((T.N z).erase n).Nonempty := card_pos.mp (by rw [card_erase_of_mem hnN,T.N_card h]; decide)
  obtain ⟨R,hr,hR,hfree⟩ := T.route_vacancy hc ex ey hind h (erase_subset _ _) (subset_refl _)
    hN (card_pos.mp (by rw [T.M_card h]; decide)) (mem_union_right _ hm) ⟨v,hv',hvV⟩
  have hnM : n ∉ T.M := fun he => (T.mem_M.mp he) hnU
  have hhead := hr.2.2.1 p ep (show n ∉ (T.N z).erase n ∪ T.M by simp [hnM])
  have hnR : n ∈ R.N z := by rw [hr.N_eq]; exact hnN
  have hmR : m ∈ R.M := by rw [hr.M_eq]; exact hm
  obtain ⟨S,hs,hS,hp,_,_⟩ := R.slide_to hc ex ey hind hR hnR hmR
    (i := n) (j := m) (.inl ⟨rfl,rfl⟩) ep hhead hfree
  have hsub : (T.N z).erase n ∪ T.M ⊆ T.N z ∪ T.M := union_subset_union (erase_subset _ _) (subset_refl _)
  have hsub' : ({n,m}:Finset (Fin 7)) ⊆ T.N z ∪ T.M := by
    intro c hc
    rcases mem_insert.mp hc with he | he
    · exact he.symm ▸ mem_union_left T.M hnN
    · exact (mem_singleton.mp he).symm ▸ mem_union_right (T.N z) hm
  refine ⟨S,(hr.mono hsub).trans (hs.mono hsub'),hS,?_⟩
  rw [hp,hs.M_eq,hr.M_eq]
  exact hm

/-- A specific occupied M-position is protected while a given
N-position is freed; this uses the second M-position, not a
nonphysical token swap. -/
theorem protect_M_free_N (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m a : Fin 7} (h : T.OneSlot z)
    (hm : m ∈ T.M) (hmV : m ∈ T.Vpal) (ha : a ∈ T.N z) :
    ∃ S : DoubleStarTable G x y s, T.Routed z (T.N z ∪ T.M.erase m) S ∧
      S.OneSlot z ∧ a ∉ S.Vpal := by
  classical
  obtain ⟨v,hv,hvV⟩ := T.active_vacancy ey h
  have hvm : v ≠ m := fun he => hvV (he.symm ▸ hmV)
  have hv' : v ∈ T.N z ∪ T.M.erase m := by
    rcases mem_union.mp hv with hn | hM
    · exact mem_union_left _ hn
    · exact mem_union_right _ (mem_erase.mpr ⟨hvm,hM⟩)
  exact T.route_vacancy hc ex ey hind h (subset_refl _) (erase_subset _ _)
    (card_pos.mp (by rw [T.N_card h]; decide))
    (card_pos.mp (by rw [card_erase_of_mem hm,T.M_card h]; decide))
    (mem_union_left _ ha) ⟨v,hv',hvV⟩

/-- R66 common terminal rule with no prefix, including all
preparatory physical moves. Any common L-row must have head z. -/
theorem common_L_head_z (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (eyp : G.Adj y p) (hps : p ≠ s)
    (haz : T.a p ≠ z) :
    T.b p = z := by
  classical
  by_contra hbz
  obtain ⟨R,hr,hR,hrho,hz⟩ := T.rho_away hc ex ey hind h (a := T.a p)
  have hRz : R.b p ≠ z := fun he => hbz ((hz p eyp).1 he)
  obtain ⟨S,hs,hS,hm⟩ := R.head_to_M hc ex ey hind hR eyp hps hRz
  have ha : S.a p = T.a p := (hs.1.1 p ep hps).trans (hr.1 p ep hps)
  have han : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,ha ▸ haz,
    fun he => hrho ((hs.2.1.symm.trans he.symm).trans ha)⟩
  obtain ⟨F,hf,hF,hvac⟩ := S.protect_M_free_N hc ex ey hind hS hm (S.b_mem_V eyp) han
  have hmb : S.b p ∉ S.N z ∪ S.M.erase (S.b p) := by
    simp only [mem_union,mem_erase,not_or]
    exact ⟨fun hn => (S.mem_M.mp hm) (S.mem_N.mp hn).1,fun hn => hn.1 rfl⟩
  have hkeep := hf.2.2.1 p eyp hmb
  have hFA := hf.1.1 p ep hps
  have hFm : F.b p ∉ F.U := by rw [hkeep,hf.1.U_eq]; exact S.mem_M.mp hm
  have hFz : F.a p ≠ z := (hFA.trans ha) ▸ haz
  exact F.common_terminal hc ex ey hind ep eyp hps
    (hF.miss _ (F.a_mem_U ep hps) hFz) (hFA.symm ▸ hvac) hFm

/-- Consequently two distinct common L-rows cannot exist. -/
theorem two_common_L_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (eyp : G.Adj y p) (hps : p ≠ s)
    (eq : G.Adj x q) (eyq : G.Adj y q) (hqs : q ≠ s)
    (hpq : p ≠ q) (hpz : T.a p ≠ z) (hqz : T.a q ≠ z) : False :=
  T.b_inj p q eyp eyq hpq
    ((T.common_L_head_z hc ex ey hind h ep eyp hps hpz).trans
      (T.common_L_head_z hc ex ey hind h eq eyq hqs hqz).symm)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.rho_away
#print axioms Main7A2.AuditSpecial.DoubleStarTable.head_to_M
#print axioms Main7A2.AuditSpecial.DoubleStarTable.protect_M_free_N
#print axioms Main7A2.AuditSpecial.DoubleStarTable.common_L_head_z
#print axioms Main7A2.AuditSpecial.DoubleStarTable.two_common_L_impossible
