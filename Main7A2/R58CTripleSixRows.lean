import Main7A2.R58CTripleSixPalette
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three five-owners of a common six are pairwise independent.
The R81 adjacent-root isolation gives this without a charge bound. -/
theorem r58c_triple_six_independent (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ G.Adj x y := by
  classical
  intro e
  let R : FiveFiveRoot G x y := ⟨e,hx,hy⟩
  have h := R.common_six_four_full hc hs ex.symm ey.symm
  have h' := (r58c_triple_six_profile hc hs hx hy hz ex ey ez hxy hxz hyz).1
  omega

/-- The one-slot restoration applies at any two distinct physical
nonroot rows of the triple-six configuration, including private
nonfull rows. This no longer needs another six-neighbour. -/
theorem r58c_triple_six_two_rows_impossible (hc : SevenCritical G)
    {s x y z p q : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ep : G.Adj x p) (hps : p ≠ s) (eq : G.Adj x q) (hqs : q ≠ s)
    (hpq : p ≠ q) (hp : G.Adj y p ∨ G.degree p < 7)
    (hq : G.Adj y q ∨ G.degree q < 7) : False := by
  classical
  have hind := r58c_triple_six_independent hc hs hx hy hz ex ey ez hxy hxz hyz
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour ex
  let f : (FanRoot G s x).Adj s y := fanRoot_spoke_iff.mpr ⟨ey,hxy.symm⟩
  let g : (FanRoot G s x).Adj s z := fanRoot_spoke_iff.mpr ⟨ez,hxz.symm⟩
  have he := r58c_triple_six_palette hc hs hx hy hz ex ey ez hxy hxz hyz φ f g
  have hf : φ.colour f ∈ commonPresent φ := by rw [he]; simp
  obtain ⟨T,c,hT⟩ := r80_oneSlot_from_root hc ex ey hs hx hy hxy hind φ f hf
  exact T.joint_restoration hc ex.symm ey.symm hind hT ep hps eq hqs hpq
    (hp.elim Or.inl (T.nonfull_counted ep hps))
    (hq.elim Or.inl (T.nonfull_counted eq hqs))

/-- At most one nonroot counted row; this simultaneously bounds
the shared full rows and the extra six/other nonfull neighbours. -/
theorem r58c_triple_six_counted_cap (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (((G.neighborFinset x).erase s).filter
      (fun p => G.Adj y p ∨ G.degree p < 7)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpN,hp⟩ := mem_filter.mp hp
  obtain ⟨hqN,hq⟩ := mem_filter.mp hq
  obtain ⟨hps,hpN⟩ := mem_erase.mp hpN
  obtain ⟨hqs,hqN⟩ := mem_erase.mp hqN
  by_contra hn
  exact r58c_triple_six_two_rows_impossible hc hs hx hy hz ex ey ez hxy hxz hyz
    ((G.mem_neighborFinset x p).1 hpN) hps ((G.mem_neighborFinset x q).1 hqN) hqs hn hp hq

/-- The two owners have at most one shared full neighbour;
the proof uses the actual joint restoration theorem. -/
theorem r58c_triple_six_common_full_cap (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (fullNeighbours G x ∩ fullNeighbours G y).card ≤ 1 := by
  classical
  have h := r58c_triple_six_counted_cap hc hs hx hy hz ex ey ez hxy hxz hyz
  apply le_trans (card_le_card _) h
  intro w hw
  obtain ⟨hwx,hwy⟩ := mem_inter.mp hw
  obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G x w).1 hwx
  have hws : w ≠ s := by intro h; rw [h,hs] at hw7; omega
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hws,(G.mem_neighborFinset x w).2 ew⟩,
    .inl ((mem_fullNeighbours G y w).1 hwy).1⟩

/-- Each owner has at least three full neighbours. An extra
nonfull row forces the pair's common full neighbourhood empty. -/
theorem r58c_triple_six_owner_capacity (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ (fullNeighbours G x).card ∧
    (∀ p, G.Adj x p → p ≠ s → G.degree p < 7 →
      Disjoint (fullNeighbours G x) (fullNeighbours G y)) := by
  classical
  let N := (G.neighborFinset x).erase s
  let B := N.filter (fun p => G.degree p < 7)
  have hN : N.card = 4 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset x s).2 ex.symm),SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hcap := r58c_triple_six_counted_cap hc hs hx hy hz ex ey ez hxy hxz hyz
  have hB : B.card ≤ 1 := by
    apply le_trans (card_le_card _) hcap
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,.inr (mem_filter.mp hp).2⟩
  have hpart := card_filter_add_card_filter_not (s := N) (fun p => G.degree p < 7)
  have hF : N.filter (fun p => ¬ G.degree p < 7) = fullNeighbours G x := by
    ext p
    simp only [N,mem_filter,mem_erase,SimpleGraph.mem_neighborFinset,mem_fullNeighbours,not_lt]
    have hmax := hc.max_degree_le p
    constructor
    · rintro ⟨⟨_,e⟩,hd⟩
      exact ⟨e,by omega⟩
    · rintro ⟨e,hd⟩
      refine ⟨⟨?_,e⟩,by omega⟩
      intro h
      rw [h,hs] at hd
      omega
  rw [hF] at hpart
  change B.card + (fullNeighbours G x).card = N.card at hpart
  refine ⟨by omega,?_⟩
  intro p ep hps hp
  apply disjoint_left.mpr
  intro w hwx hwy
  obtain ⟨ewx,hw7⟩ := (mem_fullNeighbours G x w).1 hwx
  have hws : w ≠ s := by intro h; rw [h,hs] at hw7; omega
  have hpw : p ≠ w := by intro h; rw [h] at hp; omega
  exact r58c_triple_six_two_rows_impossible hc hs hx hy hz ex ey ez hxy hxz hyz
    ep hps ewx hws hpw (.inr hp) (.inl ((mem_fullNeighbours G y w).1 hwy).1)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r58c_triple_six_independent
#print axioms Main7A2.AuditSpecial.r58c_triple_six_two_rows_impossible
#print axioms Main7A2.AuditSpecial.r58c_triple_six_counted_cap
#print axioms Main7A2.AuditSpecial.r58c_triple_six_common_full_cap
#print axioms Main7A2.AuditSpecial.r58c_triple_six_owner_capacity
