import Main7A2.AuditR79R66OneSlotMoves
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- A route fixes all y-labels initially outside the allowed positions B. -/
def Routed (z : Fin 7) (B : Finset (Fin 7)) (S : DoubleStarTable G x y s) : Prop :=
  T.Stable z S ∧ S.b s = T.b s ∧
    (∀ v, G.Adj y v → T.b v ∉ B → S.b v = T.b v) ∧
    (∀ c, c ∉ B → (c ∈ S.Vpal ↔ c ∈ T.Vpal))

theorem routed_refl (z : Fin 7) (B : Finset (Fin 7)) : T.Routed z B T :=
  ⟨T.stable_refl z,rfl,fun _ _ _ => rfl,fun _ _ => Iff.rfl⟩

theorem Routed.trans {T S R : DoubleStarTable G x y s} {z : Fin 7} {B : Finset (Fin 7)}
    (h : T.Routed z B S) (h' : S.Routed z B R) : T.Routed z B R :=
  ⟨h.1.trans h'.1,h'.2.1.trans h.2.1,fun v e hn =>
    (h'.2.2.1 v e (by rw [h.2.2.1 v e hn]; exact hn)).trans (h.2.2.1 v e hn),
    fun c hn => (h'.2.2.2 c hn).trans (h.2.2.2 c hn)⟩

theorem Routed.N_eq {T S : DoubleStarTable G x y s} {z : Fin 7} {B : Finset (Fin 7)}
    (h : T.Routed z B S) : S.N z = T.N z := by
  unfold N
  rw [h.1.U_eq,h.2.1]

theorem Routed.M_eq {T S : DoubleStarTable G x y s} {z : Fin 7} {B : Finset (Fin 7)}
    (h : T.Routed z B S) : S.M = T.M := by unfold M; rw [h.1.U_eq]

theorem Routed.mono {T S : DoubleStarTable G x y s} {z : Fin 7} {B C : Finset (Fin 7)}
    (h : T.Routed z B S) (hBC : B ⊆ C) : T.Routed z C S :=
  ⟨h.1,h.2.1,fun v ev hn => h.2.2.1 v ev (fun h' => hn (hBC h')),
    fun c hn => h.2.2.2 c (fun h' => hn (hBC h'))⟩

/-- Source-to-destination form of slide; explicitly tracks the
physical token and all other y-row labels. -/
theorem slide_to (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z n m i j : Fin 7} (h : T.OneSlot z)
    (hn : n ∈ T.N z) (hm : m ∈ T.M)
    (hij : (i = n ∧ j = m) ∨ (i = m ∧ j = n))
    {p : W} (ep : G.Adj y p) (hp : T.b p = i) (hj : j ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s,
      T.Routed z ({n,m}:Finset (Fin 7)) S ∧ S.OneSlot z ∧
      S.b p = j ∧ (∀ v, G.Adj y v → v ≠ p → S.b v = T.b v) ∧
      S.Vpal = insert j (T.Vpal.erase i) := by
  classical
  have hswap : Equiv.swap n m (T.b p) = j := by
    rw [hp]
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have hp' : T.b p = n ∨ T.b p = m := by rw [hp]; exact hij.elim (fun h => .inl h.1) (fun h => .inr h.1)
  obtain ⟨S,hst,hs,hr,hb,hpal⟩ := T.slide hc ex ey hind h hn hm ep hp' (hswap.symm ▸ hj)
  rw [hswap,hp] at hpal
  have hf (v : W) (ev : G.Adj y v) (hne : v ≠ p) : S.b v = T.b v := by rw [hb v ev,if_neg hne]
  refine ⟨S,⟨hst,hr,?_,?_⟩,hs,by rw [hb p ep,if_pos rfl,hswap],hf,hpal⟩
  · intro v ev hn'
    apply hf v ev
    intro he
    subst v
    exact hn' (by rw [hp]; rcases hij with h | h <;> simp [h.1])
  · intro c hc
    have hcn : c ≠ n := fun he => hc (by simp [he])
    have hcm : c ≠ m := fun he => hc (by simp [he])
    have hci : c ≠ i := hij.elim (fun h he => hcn (he.trans h.1)) (fun h he => hcm (he.trans h.1))
    have hcj : c ≠ j := hij.elim (fun h he => hcm (he.trans h.2)) (fun h he => hcn (he.trans h.2))
    rw [hpal]
    simp [hcj,hci]

/-- If an occupied source and a vacant target lie on opposite
sides, move the unique source token and free its old position. -/
theorem free_cross (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z n m i j : Fin 7} (h : T.OneSlot z)
    (hn : n ∈ T.N z) (hm : m ∈ T.M)
    (hij : (i = n ∧ j = m) ∨ (i = m ∧ j = n))
    (hi : i ∈ T.Vpal) (hj : j ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s, T.Routed z ({n,m}:Finset (Fin 7)) S ∧
      S.OneSlot z ∧ i ∉ S.Vpal ∧ S.Vpal = insert j (T.Vpal.erase i) := by
  classical
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  obtain ⟨p,ep,hp⟩ := T.V_row hi
  obtain ⟨S,hr,hs,_,_,hv⟩ := T.slide_to hc ex ey hind h hn hm hij ep hp hj
  exact ⟨S,hr,hs,by rw [hv]; simp [hne],hv⟩

private theorem pair_subset_union {a b : Fin 7} {A B : Finset (Fin 7)}
    (ha : a ∈ A) (hb : b ∈ B) : ({a,b}:Finset (Fin 7)) ⊆ A ∪ B := by
  intro d hd
  rcases mem_insert.mp hd with h | h
  · exact h.symm ▸ mem_union_left B ha
  · exact (mem_singleton.mp h).symm ▸ mem_union_right A hb

/-- Vacancy routing on any nonempty sub-bipartition N',M':
at most two actual physical slides free the specified position.
No move touches a colour outside N' union M'. -/
theorem route_vacancy (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z c : Fin 7} (h : T.OneSlot z)
    {A B : Finset (Fin 7)} (hA : A ⊆ T.N z) (hB : B ⊆ T.M)
    (ha : A.Nonempty) (hb : B.Nonempty) (hcAB : c ∈ A ∪ B)
    (hv : ∃ v ∈ A ∪ B, v ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s, T.Routed z (A ∪ B) S ∧
      S.OneSlot z ∧ c ∉ S.Vpal := by
  classical
  by_cases hc' : c ∈ T.Vpal
  · obtain ⟨v,hvAB,hv'⟩ := hv
    have hcv : c ≠ v := fun he => hv' (he ▸ hc')
    rcases mem_union.mp hcAB with hcA | hcB
    · rcases mem_union.mp hvAB with hvA | hvB
      · obtain ⟨m,hm⟩ := hb
        by_cases hmV : m ∈ T.Vpal
        · obtain ⟨S,hr,hs,hm',_⟩ := T.free_cross hc ex ey hind h (hA hvA) (hB hm)
            (i := m) (j := v) (.inr ⟨rfl,rfl⟩) hmV hv'
          have hroute := hr.mono (show ({v,m}:Finset (Fin 7)) ⊆ A ∪ B from pair_subset_union hvA hm)
          have hcS : c ∈ S.Vpal := by
            obtain ⟨p,ep,hp⟩ := T.V_row hc'
            have hcm : c ≠ m := fun he => (T.mem_M.mp (hB hm)) (he ▸ (T.mem_N.mp (hA hcA)).1)
            have hf := hr.2.2.1 p ep (by simp [hp,hcv,hcm])
            exact (hf.trans hp) ▸ S.b_mem_V ep
          obtain ⟨R,hr',hR,hvac,_⟩ := S.free_cross hc ex ey hind hs
            (by rw [hr.N_eq]; exact hA hcA) (by rw [hr.M_eq]; exact hB hm)
            (i := c) (j := m) (.inl ⟨rfl,rfl⟩) hcS hm'
          exact ⟨R,hroute.trans (hr'.mono (pair_subset_union hcA hm)),hR,hvac⟩
        · obtain ⟨S,hr,hs,hvac,_⟩ := T.free_cross hc ex ey hind h (hA hcA) (hB hm)
            (i := c) (j := m) (.inl ⟨rfl,rfl⟩) hc' hmV
          exact ⟨S,hr.mono (pair_subset_union hcA hm),hs,hvac⟩
      · obtain ⟨S,hr,hs,hvac,_⟩ := T.free_cross hc ex ey hind h (hA hcA) (hB hvB)
          (i := c) (j := v) (.inl ⟨rfl,rfl⟩) hc' hv'
        exact ⟨S,hr.mono (pair_subset_union hcA hvB),hs,hvac⟩
    · rcases mem_union.mp hvAB with hvA | hvB
      · obtain ⟨S,hr,hs,hvac,_⟩ := T.free_cross hc ex ey hind h (hA hvA) (hB hcB)
          (i := c) (j := v) (.inr ⟨rfl,rfl⟩) hc' hv'
        exact ⟨S,hr.mono (pair_subset_union hvA hcB),hs,hvac⟩
      · obtain ⟨n,hn⟩ := ha
        by_cases hnV : n ∈ T.Vpal
        · obtain ⟨S,hr,hs,hn',_⟩ := T.free_cross hc ex ey hind h (hA hn) (hB hvB)
            (i := n) (j := v) (.inl ⟨rfl,rfl⟩) hnV hv'
          have hroute := hr.mono (show ({n,v}:Finset (Fin 7)) ⊆ A ∪ B from pair_subset_union hn hvB)
          have hcS : c ∈ S.Vpal := by
            obtain ⟨p,ep,hp⟩ := T.V_row hc'
            have hcn : c ≠ n := fun he => (T.mem_M.mp (hB hcB)) (he.symm ▸ (T.mem_N.mp (hA hn)).1)
            have hf := hr.2.2.1 p ep (by simp [hp,hcn,hcv])
            exact (hf.trans hp) ▸ S.b_mem_V ep
          obtain ⟨R,hr',hR,hvac,_⟩ := S.free_cross hc ex ey hind hs
            (by rw [hr.N_eq]; exact hA hn) (by rw [hr.M_eq]; exact hB hcB)
            (i := c) (j := n) (.inr ⟨rfl,rfl⟩) hcS hn'
          exact ⟨R,hroute.trans (hr'.mono (pair_subset_union hn hcB)),hR,hvac⟩
        · obtain ⟨S,hr,hs,hvac,_⟩ := T.free_cross hc ex ey hind h (hA hn) (hB hcB)
            (i := c) (j := n) (.inr ⟨rfl,rfl⟩) hc' hnV
          exact ⟨S,hr.mono (pair_subset_union hn hcB),hs,hvac⟩
  · exact ⟨T,T.routed_refl z _,h,hc'⟩

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.slide_to
#print axioms Main7A2.AuditSpecial.DoubleStarTable.route_vacancy
