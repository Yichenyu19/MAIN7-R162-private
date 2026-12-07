import Main7A2.AuditR78R66DoubleStarTransfer
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- Fixed physical x-assignments, fixed root missing set,
and fixed missing status of the distinguished Z-colour. -/
def Stable (z : Fin 7) (S : DoubleStarTable G x y s) : Prop :=
  (∀ v, G.Adj x v → v ≠ s → S.a v = T.a v) ∧
  (∀ c, S.col.Missing s c ↔ T.col.Missing s c) ∧
  (∀ v, S.col.Missing v z ↔ T.col.Missing v z)

theorem stable_refl (z : Fin 7) : T.Stable z T :=
  ⟨fun _ _ _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem Stable.trans {T S R : DoubleStarTable G x y s} {z : Fin 7}
    (h : T.Stable z S) (h' : S.Stable z R) : T.Stable z R :=
  ⟨fun v e hn => (h'.1 v e hn).trans (h.1 v e hn),
    fun c => (h'.2.1 c).trans (h.2.1 c),fun v => (h'.2.2 v).trans (h.2.2 v)⟩

theorem Stable.U_eq {T S : DoubleStarTable G x y s} {z : Fin 7}
    (h : T.Stable z S) : S.U = T.U := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨v,e,hn,he⟩ := S.U_row hc
    exact (h.1 v e hn).symm.trans he ▸ T.a_mem_U e hn
  · intro hc
    obtain ⟨v,e,hn,he⟩ := T.U_row hc
    exact (h.1 v e hn).trans he ▸ S.a_mem_U e hn

/-- The exact seven-colour one-slot regime: four x labels, five
y labels, and three designated missing colours at the shared row. -/
structure OneSlot (T : DoubleStarTable G x y s) (z : Fin 7) : Prop where
  leftCard : T.U.card = 4
  rightCard : T.Vpal.card = 5
  zmem : z ∈ T.U
  rho : T.b s ∈ T.U
  rho_ne : T.b s ≠ z
  miss : ∀ c ∈ T.U, c ≠ z → T.col.Missing s c

def N (z : Fin 7) : Finset (Fin 7) := (T.U.erase z).erase (T.b s)
def M : Finset (Fin 7) := univ \ T.U

theorem N_card {z : Fin 7} (h : T.OneSlot z) : (T.N z).card = 2 := by
  unfold N
  rw [card_erase_of_mem (mem_erase.mpr ⟨h.rho_ne,h.rho⟩),card_erase_of_mem h.zmem,h.leftCard]

theorem M_card {z : Fin 7} (h : T.OneSlot z) : T.M.card = 3 := by
  unfold M
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.leftCard]

theorem OneSlot.transfer {T S : DoubleStarTable G x y s} {z : Fin 7}
    (h : T.OneSlot z) (hS : T.Stable z S)
    (hV : S.Vpal.card = T.Vpal.card) (hr : S.b s ∈ T.U) (hrz : S.b s ≠ z) :
    S.OneSlot z := by
  rw [← hS.U_eq] at hr
  exact ⟨by rw [hS.U_eq,h.leftCard],hV.trans h.rightCard,
    hS.U_eq.symm ▸ h.zmem,hr,hrz,
    fun c hc hn => (hS.2.1 c).2 (h.miss c (hS.U_eq ▸ hc) hn)⟩

theorem mem_N {z n : Fin 7} : n ∈ T.N z ↔ n ∈ T.U ∧ n ≠ z ∧ n ≠ T.b s := by
  simp only [N,mem_erase]
  tauto

theorem mem_M {m : Fin 7} : m ∈ T.M ↔ m ∉ T.U := by simp [M]

/-- R66 palette slide as an exact change of the occupied-position set. -/
theorem slide (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z n m : Fin 7} (h : T.OneSlot z)
    (hn : n ∈ T.N z) (hm : m ∈ T.M)
    {p : W} (ep : G.Adj y p) (hp : T.b p = n ∨ T.b p = m)
    (hd : Equiv.swap n m (T.b p) ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s,
      T.Stable z S ∧ S.OneSlot z ∧ S.b s = T.b s ∧
      (∀ v, G.Adj y v → S.b v = if v = p then Equiv.swap n m (T.b p) else T.b v) ∧
      S.Vpal = insert (Equiv.swap n m (T.b p)) (T.Vpal.erase (T.b p)) := by
  classical
  obtain ⟨hnU,hnz,hnr⟩ := T.mem_N.mp hn
  have hmU := T.mem_M.mp hm
  have hmz : m ≠ z := fun he => hmU (he.symm ▸ h.zmem)
  have hmr : T.b s ≠ m := fun he => hmU (he ▸ h.rho)
  obtain ⟨S,ha,hb,hs,hfix⟩ := T.transfer hc ex ey hind hnU hmU
    (h.miss n hnU hnz) hnr.symm hmr ep hp hd
  have hpS : p ≠ s := by
    intro he
    subst p
    exact hp.elim hnr.symm hmr
  have hr : S.b s = T.b s := by rw [hb s ey,if_neg hpS.symm]
  have hst : T.Stable z S := ⟨ha,hs,fun v => hfix v z hnz.symm hmz.symm⟩
  have hcV := S.Vpal_card
  rw [← T.Vpal_card] at hcV
  have hslot := h.transfer hst hcV (hr.symm ▸ h.rho) (hr ▸ h.rho_ne)
  refine ⟨S,hst,hslot,hr,hb,?_⟩
  ext c
  simp only [mem_insert,mem_erase]
  constructor
  · intro hcs
    obtain ⟨v,ev,hv⟩ := S.V_row hcs
    rw [hb v ev] at hv
    by_cases hvp : v = p
    · subst v; left; simpa using hv.symm
    · right
      rw [if_neg hvp] at hv
      exact ⟨fun he => T.b_inj v p ev ep hvp (hv.trans he),
        hv ▸ T.b_mem_V ev⟩
  · rintro (rfl | ⟨hne,hcv⟩)
    · exact (by rw [hb p ep,if_pos rfl] : S.b p = Equiv.swap n m (T.b p)) ▸ S.b_mem_V ep
    · obtain ⟨v,ev,hv⟩ := T.V_row hcv
      have hvp : v ≠ p := fun he => hne (hv.symm.trans (congrArg T.b he))
      exact (show S.b v = c by rw [hb v ev,if_neg hvp,hv]) ▸ S.b_mem_V ev

/-- Reselect the colour of ys to any vacant L-position. -/
theorem pivot (ey : G.Adj y s) {z d : Fin 7} (h : T.OneSlot z)
    (hdU : d ∈ T.U) (hdz : d ≠ z) (hdV : d ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s, T.Stable z S ∧ S.OneSlot z ∧
      S.b s = d ∧ (∀ v, G.Adj y v → v ≠ s → S.b v = T.b v) ∧
      S.Vpal = insert d (T.Vpal.erase (T.b s)) := by
  classical
  let S := T.reselected s ey d (h.miss d hdU hdz) hdV (fun _ hn => (hn rfl).elim)
  have hst : T.Stable z S := T.stable_refl z
  have hb : S.b s = d := by simp [S,reselected]
  have hfix (v : W) (ev : G.Adj y v) (hn : v ≠ s) : S.b v = T.b v := by simp [S,reselected,hn]
  have hV := S.Vpal_card.trans T.Vpal_card.symm
  have hslot := h.transfer hst hV (hb.symm ▸ hdU) (hb ▸ hdz)
  refine ⟨S,hst,hslot,hb,hfix,?_⟩
  ext c
  simp only [mem_insert,mem_erase]
  constructor
  · intro hc
    obtain ⟨v,ev,hv⟩ := S.V_row hc
    by_cases hn : v = s
    · subst v; exact .inl (hv.symm.trans hb)
    · rw [hfix v ev hn] at hv
      exact .inr ⟨fun he => T.b_inj v s ev ey hn (hv.trans he),hv ▸ T.b_mem_V ev⟩
  · rintro (rfl | ⟨hn,hc⟩)
    · exact hb ▸ S.b_mem_V ey
    · obtain ⟨v,ev,hv⟩ := T.V_row hc
      have hvs : v ≠ s := fun he => hn (hv.symm.trans (congrArg T.b he))
      exact ((hfix v ev hvs).trans hv) ▸ S.b_mem_V ev

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.slide
#print axioms Main7A2.AuditSpecial.DoubleStarTable.pivot
