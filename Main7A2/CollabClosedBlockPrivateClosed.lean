import Main7A2.CollabPrivatePositiveClosed
import Main7A2.CollabPrivatePositiveTable
import Main7A2.CollabClosedBlockPrivateEntry
open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial.ProtectedRouting
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Physical private-root capacity for the double-six specialization. -/
theorem collab_private_double_six_impossible (hc : SevenCritical G)
    {x y s t : V} (P : PrivateDoubleSixPair G x y s t) : False := by
  classical
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp P.common
  have hu : u ∈ (fullNeighbours G x).filter (G.Adj y) := by rw [he]; simp
  have hv : v ∈ (fullNeighbours G x).filter (G.Adj y) := by rw [he]; simp
  obtain ⟨eux,du⟩ := (mem_fullNeighbours G x u).1 (mem_filter.mp hu).1
  obtain ⟨evx,dv⟩ := (mem_fullNeighbours G x v).1 (mem_filter.mp hv).1
  have eyu := (mem_filter.mp hu).2
  have eyv := (mem_filter.mp hv).2
  have hsu : s ≠ u := by intro h; have hd := P.ds; rw [h,du] at hd; omega
  have hsv : s ≠ v := by intro h; have hd := P.ds; rw [h,dv] at hd; omega
  have htu : t ≠ u := by intro h; have hd := P.dt; rw [h,du] at hd; omega
  have htv : t ≠ v := by intro h; have hd := P.dt; rw [h,dv] at hd; omega
  let S : Finset V := {s,t,u,v}
  have hSc : S.card = 4 := by simp [S,P.st,hsu,hsv,htu,htv,huv]
  have hxc : (G.neighborFinset x).card = 5 := by
    exact P.dx
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (G.neighborFinset x).card by omega)
  have eqx := (G.mem_neighborFinset x q).1 hq
  have hqs : q ≠ s := fun h => hqn (by simp [S,h])
  have hqt : q ≠ t := fun h => hqn (by simp [S,h])
  have hqu : q ≠ u := fun h => hqn (by simp [S,h])
  have hqv : q ≠ v := fun h => hqn (by simp [S,h])
  let w : Fin 2 → V := fun i => if i = 0 then u else v
  have hw : Function.Injective w := by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp_all [w]
  have htw : ∀ i, t ≠ w i := by intro i; fin_cases i <;> simp [w,htu,htv]
  have hqw : ∀ i, q ≠ w i := by intro i; fin_cases i <;> simp [w,hqu,hqv]
  let f : ∀ i, (FanRoot G x s).Adj x (w i) := by
    intro i
    fin_cases i
    · simpa [w] using (fanRoot_adj_of_ne eux.symm eux.ne.symm hsu.symm).symm
    · simpa [w] using (fanRoot_adj_of_ne evx.symm evx.ne.symm hsv.symm).symm
  have hys : y ≠ s := by intro h; exact P.nxy (h.symm ▸ P.exs)
  let g : ∀ i, (FanRoot G x s).Adj y (w i) := by
    intro i
    fin_cases i
    · simpa [w] using (fanRoot_adj_of_ne eyu P.xy.symm hys)
    · simpa [w] using (fanRoot_adj_of_ne eyv P.xy.symm hys)
  have hty : t ≠ y := by intro h; exact P.nxy (h ▸ P.ext)
  have l : (FanRoot G x s).Adj x t :=
    (fanRoot_adj_of_ne P.ext.symm P.ext.ne.symm P.st.symm).symm
  have j : (FanRoot G x s).Adj x q :=
    (fanRoot_adj_of_ne eqx.symm eqx.ne.symm hqs).symm
  obtain ⟨φ,hv⟩ := private_positive_table hc P.exs P.dx P.ds P.dy P.xy.symm hys P.ext P.dt P.st.symm
  exact collab_positive_private_impossible w f g hc P.exs P.dx P.ds P.dy P.dt P.xy.symm hys P.nxy
    P.ext.ne.symm hty P.st.symm P.nyt hw htw hqw hqt.symm φ l j hv

/-- All nonempty low-charge closed five-blocks are singletons. -/
theorem collab_closed_five_block_rigidity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (hpos : B.Nonempty)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∃ y, B = {y} ∧ clmzCharge G y = 1 :=
  collab_block_private_terminal_reduction hc hS (fun _ _ _ _ P => collab_private_double_six_impossible hc P) hB hpos hμ

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_private_double_six_impossible
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_closed_five_block_rigidity
