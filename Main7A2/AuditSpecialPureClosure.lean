import Main7A2.AuditSpecialChargeEquality

open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The remaining four/five vertex path contract for B in the pure
degree region. Its hypotheses refer to actual physical vertices. -/
def PureBLocal (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y w q : V, G.degree x = 3 → G.degree y = 6 → G.Adj x y →
    G.degree w = 7 → (lowHits G w).card = 0 → G.Adj y w →
    G.Adj w q → q ≠ y →
      G.degree q = 7 ∧ (¬ G.Adj x q → (lowHits G q).card = 0)

/-- B's equality case contradicts the seven physical neighbours
of any one of its clean donors. -/
theorem pure_no_B_of_local (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hloc : PureBLocal G)
    (hS : defectSum G ≤ 2) : ∀ y, y ∉ clmzB G := by
  classical
  intro y hyB
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  let Z := (univ : Finset V).filter (fun w => G.degree w = 7 ∧ (lowHits G w).card = 0)
  have hZ : Z.card ≤ 3 := pure_clean_card_le_three hc hd hex hS hyB
  have hdonor := cubic_six_three_clean hc eyx.symm hx hy
  unfold neighboursIn at hdonor
  rw [← Finset.sum_filter] at hdonor
  have hcount : 3 ≤ ((cleanFull G).filter (G.Adj y)).card := by
    simp at hdonor
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < ((cleanFull G).filter (G.Adj y)).card by omega)
  obtain ⟨hwclean,eyw⟩ := mem_filter.mp hw
  obtain ⟨hwQ,hwnL⟩ := mem_sdiff.mp hwclean
  have hw7 := (mem_degreeClass G w 7).1 hwQ
  have hwlow : (lowHits G w).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
    have hz3 : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
    have hzC := (mem_degreeClass G z 3).2 hz3
    have hp : 0 < neighboursIn G (degreeClass G 3) w := by
      unfold neighboursIn
      calc
        0 < (if G.Adj w z then (1 : ℤ) else 0) := by simp [ewz]
        _ ≤ ∑ u ∈ degreeClass G 3, if G.Adj w u then (1 : ℤ) else 0 :=
          Finset.single_le_sum (f := fun u => if G.Adj w u then (1 : ℤ) else 0)
            (fun u _ => by split_ifs <;> omega) hzC
    exact hwnL (mem_filter.mpr ⟨hwQ,hp⟩)
  have hwZ : w ∈ Z := mem_filter.mpr ⟨mem_univ _,hw7,hwlow⟩
  let X := (G.neighborFinset x).erase y
  have hX : X.card = 2 := by
    dsimp [X]
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 eyx.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hZw : (Z.erase w).card ≤ 2 := by
    have h := card_erase_of_mem hwZ
    omega
  have hcover : G.neighborFinset w ⊆ ({y} ∪ X) ∪ Z.erase w := by
    intro q hq
    have ewq := (G.mem_neighborFinset w q).1 hq
    by_cases he : q = y
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    · obtain ⟨hq7,hqclean⟩ := hloc x y w q hx hy eyx.symm hw7 hwlow eyw ewq he
      by_cases eq : G.Adj x q
      · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr
          ⟨he,(G.mem_neighborFinset x q).2 eq⟩))
      · exact mem_union_right _ (mem_erase.mpr ⟨ewq.ne.symm,
          mem_filter.mpr ⟨mem_univ _,hq7,hqclean eq⟩⟩)
  have hcard := card_le_card hcover
  rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at hcard
  have h1 := card_union_le ({y} : Finset V) X
  have h2 := card_union_le (({y} : Finset V) ∪ X) (Z.erase w)
  simp only [card_singleton,hX] at h1
  omega

/-- The whole pure 3/6/7 region is closed under precisely the two
remaining local discharging/path contracts. No global charge
nonnegativity or private-support hypothesis is needed. -/
theorem pure_edge_bound_of_local (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hloc : PureBLocal G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply edge_bound_of_defect_ge_four G
  by_contra hn
  obtain ⟨k,hk⟩ := defectSum_even G
  have hS : defectSum G ≤ 2 := by omega
  have noB := pure_no_B_of_local hc hd hex hloc hS
  have noC := pure_no_C hc hd hex hS
  exact pure_cubic_of_no_special hc hd hS
    (fun x y hx hy e => noB y ((mem_clmzB G y).2 ⟨hy,x,e.symm,hx⟩))
    (fun x z y hx hz hy hne ex ez => noC y
      ((mem_clmzC G y).2 ⟨hy,x,z,hne,ex.symm,hx,ez.symm,by omega⟩))

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.pure_no_B_of_local
#print axioms Main7A2.AuditSpecial.pure_edge_bound_of_local
