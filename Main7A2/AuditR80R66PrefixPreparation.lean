import Main7A2.AuditR80R66PrefixRestore
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

def Counted (p : W) : Prop :=
  G.Adj y p ∨ (¬ G.Adj y p ∧ ∃ e, e ≠ T.a p ∧ T.col.Missing p e)

def ReadyPrefix (p : W) (z : Fin 7) : Prop :=
  T.a p ∈ T.N z ∧ T.col.Missing p z ∧
    ((G.Adj y p ∧ T.b p = z ∧ T.a p ∉ T.Vpal) ∨
      (¬ G.Adj y p ∧ z ∉ T.Vpal))

theorem counted_iff {S : DoubleStarTable G x y s} {p : W}
    (ep : G.Adj x p) (hps : p ≠ s) : T.Counted p ↔ S.Counted p := by
  classical
  by_cases ey : G.Adj y p
  · exact iff_of_true (.inl ey) (.inl ey)
  · have aux (R : DoubleStarTable G x y s) :
        R.Counted p ↔ 2 ≤ (R.col.retainedMissing univ p).card := by
      constructor
      · intro h
        rcases h with h | ⟨_,e,he,hm⟩
        · exact (ey h).elim
        · have hsub : ({R.a p,e}:Finset (Fin 7)) ⊆ R.col.retainedMissing univ p := by
            intro c hc
            simp only [mem_insert,mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _,R.a_missing p ep hps⟩
            · exact mem_filter.mpr ⟨mem_univ _,hm⟩
          have hle := card_le_card hsub
          rw [card_pair he.symm] at hle
          exact hle
      · intro h
        obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card
          (show ({R.a p}:Finset (Fin 7)).card < (R.col.retainedMissing univ p).card by simp; omega)
        exact .inr ⟨ey,e,fun h' => hn (by simp [h']), (mem_filter.mp he).2⟩
    rw [aux T,aux S,T.missing_card_eq S p]

/-- Every counted L-row supplies an actually prepared prefix,
together with a vacant M-colour, while preserving all x-labels. -/
theorem prepare_prefix (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (hps : p ≠ s) (haz : T.a p ≠ z)
    (hp : T.Counted p) :
    ∃ S : DoubleStarTable G x y s, S.OneSlot z ∧
      (∀ v, G.Adj x v → v ≠ s → S.a v = T.a v) ∧
      S.ReadyPrefix p z ∧ ∃ m ∈ S.M, m ∉ S.Vpal := by
  classical
  obtain ⟨R,hr,hR,hrho,_⟩ := T.rho_away hc ex ey hind h (a := T.a p)
  have hpa := hr.1 p ep hps
  have han : R.a p ∈ R.N z := R.mem_N.mpr ⟨R.a_mem_U ep hps,hpa ▸ haz,
    by rw [hpa]; exact hrho.symm⟩
  have hpR : R.Counted p := (T.counted_iff ep hps).1 hp
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < R.M.card by rw [R.M_card hR]; decide)
  rcases hpR with hpc | ⟨hpriv,e,he,heM⟩
  · have hbz := R.common_L_head_z hc ex ey hind hR ep hpc hps (R.mem_N.mp han).2.1
    obtain ⟨S,hs,hS,haVac⟩ := R.free_active hc ex ey hind hR (mem_union_left _ han)
    have hsa := hs.1.1 p ep hps
    have hanS : S.a p ∈ S.N z := by rw [hsa,hs.N_eq]; exact han
    have hbS : S.b p = z := (hs.2.2.1 p hpc (by rw [hbz,R.mem_active hR]; simp)).trans hbz
    have hmS : m ∈ S.M := by rw [hs.M_eq]; exact hm
    have hVacS : S.a p ∉ S.Vpal := hsa.symm ▸ haVac
    obtain ⟨F,hf,hF,hav,hmv⟩ := S.reserve_N_free_M hc ex ey hind hS
      (hbS ▸ S.b_mem_V hpc) hanS hVacS hmS
    have hfa := hf.1.1 p ep hps
    have hFB : F.b p = z := by
      have hnot : z ∉ (S.N z).erase (S.a p) ∪ S.M := by
        intro hv
        have h' : z ∈ S.N z ∪ S.M := union_subset_union (erase_subset _ _) (subset_refl _) hv
        exact ((S.mem_active hS).1 h').1 rfl
      exact (hf.2.2.1 p hpc (by rwa [hbS])).trans hbS
    exact ⟨F,hF,fun v ev hv => (hf.1.1 v ev hv).trans ((hs.1.1 v ev hv).trans (hr.1 v ev hv)),
      ⟨by rw [hfa,hf.N_eq]; exact hanS,hFB ▸ F.b_missing p hpc,
        .inl ⟨hpc,hFB,hfa.symm ▸ hav⟩⟩,
      m,by rw [hf.M_eq]; exact hmS,hmv⟩
  · have hez := R.private_L_extra_only_z hc ex ey hind hR ep hps hpriv (R.mem_N.mp han).2.1 he heM
    obtain ⟨S,hs,hS,hmV⟩ := R.free_active hc ex ey hind hR (mem_union_right _ hm)
    have hsa := hs.1.1 p ep hps
    have hanS : S.a p ∈ S.N z := by rw [hsa,hs.N_eq]; exact han
    have hpzS := (hs.1.2.2 p).2 (hez ▸ heM)
    have hmS : m ∈ S.M := by rw [hs.M_eq]; exact hm
    obtain ⟨F,hF,hFrho,hf,hpzF,hzV⟩ := S.clear_z_with_private hc ex ey hind hS ep hps hpriv hanS hpzS hmS hmV
    have hUF : F.U = S.U := by
      ext c
      constructor
      · intro hv
        obtain ⟨v,ev,hvs,he⟩ := F.U_row hv
        exact ((hf v ev hvs).symm.trans he) ▸ S.a_mem_U ev hvs
      · intro hv
        obtain ⟨v,ev,hvs,he⟩ := S.U_row hv
        exact ((hf v ev hvs).trans he) ▸ F.a_mem_U ev hvs
    have hanF : F.a p ∈ F.N z := by unfold N; rw [hf p ep hps,hUF,hFrho]; exact hanS
    have hmF : m ∈ F.M := by unfold M; rw [hUF]; exact hmS
    obtain ⟨J,hj,hJ,hmj⟩ := F.free_active hc ex ey hind hF (mem_union_right _ hmF)
    have hjp := hj.1.1 p ep hps
    have hzout : z ∉ F.N z ∪ F.M := fun he => ((F.mem_active hF).1 he).1 rfl
    exact ⟨J,hJ,fun v ev hv => (hj.1.1 v ev hv).trans ((hf v ev hv).trans
      ((hs.1.1 v ev hv).trans (hr.1 v ev hv))),
      ⟨by rw [hjp,hj.N_eq]; exact hanF,(hj.1.2.2 p).2 hpzF,
        .inr ⟨hpriv,fun he => hzV ((hj.2.2.2 z hzout).1 he)⟩⟩,
      m,by rw [hj.M_eq]; exact hmF,hmj⟩

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.counted_iff
#print axioms Main7A2.AuditSpecial.DoubleStarTable.prepare_prefix
