import Main7A2.AuditR106ClosedOwnerLocal
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The actual non-full slots of an isolated five-owner have
degree six, and all other slots belong to its full-neighbour set. -/
theorem r106_isolated_full_or_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y a : V} (dy : G.degree y = 5) (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (e : G.Adj y a) : G.degree a = 6 ∨ a ∈ fullNeighbours G y := by
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le a
  have hn5' := hn5 a e
  have hn4 : G.degree a ≠ 4 := fun h => r44c_no_tight45 G hc hS h dy e.symm
  by_cases ha : G.degree a = 6
  · exact .inl ha
  · have hd : G.degree a = 7 := by omega
    exact .inr ((mem_fullNeighbours G y a).2 ⟨e,hd⟩)

theorem r106_singleton_four_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hB : ClosedFiveBlock G {y}) (hf : (fullNeighbours G y).card = 4)
    (hp : PNeighbours G y = ∅) : False := by
  classical
  have hy : y ∈ ({y}:Finset V) := by simp
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn5 := hB.2.1 y hy
  let S := (G.neighborFinset y).filter (fun a => G.degree a = 6)
  have hpart := r68_five_six_full_partition hc dy
    (fun a e h => r44c_no_tight45 G hc hS h dy e.symm) hn5
  change (fullNeighbours G y).card + S.card = 5 at hpart
  obtain ⟨x,hx⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hxS : x ∈ S := by rw [hx]; simp
  obtain ⟨ex,dx⟩ := mem_filter.mp hxS
  have exy := (G.mem_neighborFinset y x).1 ex
  let R : FourStrongRoot G x y :=
    { edge := exy.symm
      dx := dx
      dy := dy
      arms := fun w ew hwx => by
        have hwF : w ∈ fullNeighbours G y := by
          rcases r106_isolated_full_or_six hc hS dy hn5 ew with hd | hw
          · have hh : w ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset y w).2 ew,hd⟩
            rw [hx,mem_singleton] at hh
            exact False.elim (hwx hh)
          · exact hw
        have hnp : w ∉ PNeighbours G y := by rw [hp]; simp
        obtain ⟨z,hzy,ez,hz⟩ := r106_singleton_strong hc hS hB hwF hnp
        have hzx : z ≠ x := by intro he; rw [he,dx] at hz; omega
        exact ⟨((mem_fullNeighbours G y w).1 hwF).2,z,hzx,hzy,ez,by omega⟩ }
  exact r100_ordinary_four_strong_impossible hc hS R

/-- Any two strong supports of a double-six owner are impossible
in the ordinary low-excess domain. The other full support is
selected from the actual remaining star. -/
theorem r106_double_strong_exclusion (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y w v z u : V} (dy : G.degree y = 5)
    (hn5 : ∀ a, G.Adj y a → G.degree a ≠ 5)
    (hf : (fullNeighbours G y).card = 3)
    (hw : w ∈ fullNeighbours G y) (hv : v ∈ fullNeighbours G y) (hwv : w ≠ v)
    (ez : G.Adj w z) (eu : G.Adj v u)
    (hzy : z ≠ y) (huy : u ≠ y)
    (dz : G.degree z ≤ 4) (du : G.degree u ≤ 4) : False := by
  classical
  let S := (G.neighborFinset y).filter (fun a => G.degree a = 6)
  let F := fullNeighbours G y
  have hpart := r68_five_six_full_partition hc dy
    (fun a e h => r44c_no_tight45 G hc hS h dy e.symm) hn5
  change F.card + S.card = 5 at hpart
  have hF : F.card = 3 := hf
  obtain ⟨x,h,hxh,hS2⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have hxS : x ∈ S := by rw [hS2]; simp
  have hhS : h ∈ S := by rw [hS2]; simp
  obtain ⟨ex,dx⟩ := mem_filter.mp hxS
  obtain ⟨eh,dh⟩ := mem_filter.mp hhS
  have exy := (G.mem_neighborFinset y x).1 ex
  have ehy := (G.mem_neighborFinset y h).1 eh
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w,v}:Finset V).card < F.card by rw [card_pair hwv,hF]; omega)
  have hqw : q ≠ w := fun he => hqn (by simp [he])
  have hqv : q ≠ v := fun he => hqn (by simp [he])
  obtain ⟨ew,dw⟩ := (mem_fullNeighbours G y w).1 hw
  obtain ⟨ev,dv⟩ := (mem_fullNeighbours G y v).1 hv
  obtain ⟨eq,dq⟩ := (mem_fullNeighbours G y q).1 hq
  have hwx : w ≠ x := by intro he; rw [he,dx] at dw; omega
  have hvx : v ≠ x := by intro he; rw [he,dx] at dv; omega
  have hwh : w ≠ h := by intro he; rw [he,dh] at dw; omega
  have hvh : v ≠ h := by intro he; rw [he,dh] at dv; omega
  have hqx : q ≠ x := by intro he; rw [he,dx] at dq; omega
  have hzx : z ≠ x := by intro he; rw [he,dx] at dz; omega
  have hux : u ≠ x := by intro he; rw [he,dx] at du; omega
  have hstar : F = {q,w,v} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · rw [hF]
      simp [hqw,hqv,hwv]
  let R : TwoStrongCommonRoot G x y h q :=
    { edge := exy.symm, dx := dx, dy := dy, dh := dh, eh := ehy, hx := hxh.symm
      dq := dq, eq := eq, qx := hqx
      arms := fun a ea hax hah haq => by
        have haF : a ∈ F := by
          rcases r106_isolated_full_or_six hc hS dy hn5 ea with hd | ha
          · have hh : a ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset y a).2 ea,hd⟩
            rw [hS2,mem_insert,mem_singleton] at hh
            exact False.elim (hh.elim hax hah)
          · exact ha
        rw [hstar,mem_insert,mem_insert,mem_singleton] at haF
        rcases haF.resolve_left haq with he | he
        · subst a; exact ⟨dw,z,hzx,hzy,ez,dz⟩
        · subst a; exact ⟨dv,u,hux,huy,eu,du⟩ }
  let P : ResidualArms G x y h q w v z u :=
    ⟨R,hwx,hvx,hwh,hvh,hqw.symm,hqv.symm,hwv,ew,ev,ez,eu,hzx,hzy,hux,huy,dz,du⟩
  exact P.ordinary_two_strong_impossible hc hS

theorem r106_singleton_three_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hB : ClosedFiveBlock G {y}) (hf : (fullNeighbours G y).card = 3) :
    2 ≤ (PNeighbours G y).card := by
  classical
  by_contra hn
  let D := fullNeighbours G y \ PNeighbours G y
  have hD : 2 ≤ D.card := by
    dsimp [D]
    rw [card_sdiff_of_subset (r106_private_subset y),hf]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w}:Finset V).card < D.card by simp; omega)
  obtain ⟨hwF,hwn⟩ := mem_sdiff.mp hw
  obtain ⟨hvF,hvn'⟩ := mem_sdiff.mp hv
  obtain ⟨z,hzy,ez,dz⟩ := r106_singleton_strong hc hS hB hwF hwn
  obtain ⟨u,huy,eu,du⟩ := r106_singleton_strong hc hS hB hvF hvn'
  have hy : y ∈ ({y}:Finset V) := by simp
  exact r106_double_strong_exclusion hc hS (mem_filter.mp (hB.1 hy)).2
    (hB.2.1 y hy) hf hwF hvF (fun he => hvn (by simp [he])) ez eu hzy huy (by omega) (by omega)

/-- The R66 closed-singleton rigidity corollary, in the actual
ordinary seven-critical low-excess domain. -/
theorem r106_closed_singleton_rigidity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hB : ClosedFiveBlock G {y}) (hμ : clmzCharge G y ≤ 1) :
    ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card = 3 ∧
      (fullNeighbours G y).card = 2 ∧ (PNeighbours G y).card = 2 ∧
      clmzCharge G y = 1 := by
  classical
  have hy : y ∈ ({y}:Finset V) := by simp
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hid := r106_closed_small_charge hc hS hB (by simp) hy
  have hpart := r68_five_six_full_partition hc dy hn4 (hB.2.1 y hy)
  have hf := five_full_count_ge_two_R41 hc dy
  have hsum : (fullNeighbours G y).card + (PNeighbours G y).card ≤ 4 := by
    have hh : ((fullNeighbours G y).card:ℚ) + (PNeighbours G y).card ≤ 4 := by linarith
    exact_mod_cast hh
  have hf2 : (fullNeighbours G y).card = 2 := by
    by_contra hn
    by_cases h3 : (fullNeighbours G y).card = 3
    · have hh := r106_singleton_three_full hc hS hB h3
      omega
    have h4 : (fullNeighbours G y).card = 4 := by omega
    exact r106_singleton_four_full hc hS hB h4 (card_eq_zero.mp (by omega))
  have hp := five_two_full_two_receivers hc dy hf2 hn4
  have hp2 : (PNeighbours G y).card = 2 := by omega
  rw [hf2,hp2] at hid
  norm_num at hid
  exact ⟨by omega,hf2,hp2,hid⟩

theorem r106_closed_singleton_margin (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hB : ClosedFiveBlock G {y}) : 1 ≤ clmzCharge G y := by
  by_contra hn
  have h := r106_closed_singleton_rigidity hc hS hB (by linarith)
  linarith [h.2.2.2]

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_singleton_four_full
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_double_strong_exclusion
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_singleton_three_full
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_singleton_rigidity
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_singleton_margin
