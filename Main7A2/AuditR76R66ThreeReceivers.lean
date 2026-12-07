import Main7A2.AuditR76R66LockedCapacity
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open AuditReceiver.General
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem LockedRoot.two_remote_capacity {x y s : V} (R : LockedRoot G x y s)
    (hc : SevenCritical G) {z t : V} (A : LockedRemote G x y s z)
    (B : LockedRemote G x y s t) (hzt : z ≠ t) :
    (7-G.degree z) + (7-G.degree t) ≤ G.degree s - 1 := by
  classical
  have h := R.capacity hc ({z,t}:Finset V) (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨A⟩
    · exact ⟨B⟩)
  simpa [hzt] using h

/-- D.8 and its required two-receiver premise in the universally
locked six-stem case. The lower bound uses the actual remote full
neighbours of the root support, not fictitious distinct arms. -/
theorem r76_locked_six_receiver_bounds (hc : SevenCritical G)
    {x y s : V} (R : LockedRoot G x y s) (hs : G.degree s = 6) :
    2 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y ∧
      ((ActualClean G).card ≤ 1 →
        3 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G) y) := by
  classical
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  let N := F.filter (fun w => ¬ G.Adj x w)
  let S := F.filter (G.Adj x)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency R.root.symm
    change 8 ≤ G.degree x + F.card at h
    have hx := R.dx
    omega
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwF,exw⟩ := mem_filter.mp hw
      have eyw := (G.mem_neighborFinset y w).1 (mem_filter.mp hwF).1
      exact mem_erase.mpr ⟨eyw.ne.symm,(G.mem_neighborFinset x w).2 exw⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 R.root),
      SimpleGraph.card_neighborFinset_eq_degree,R.dx] at h
    omega
  have hpart := card_filter_add_card_filter_not (s := F) (G.Adj x)
  change S.card + N.card = F.card at hpart
  have hN : 3 ≤ N.card := by omega
  have data (w : V) (hw : w ∈ N) :
      G.Adj y w ∧ G.degree w = 7 ∧ w ≠ x ∧ ¬ G.Adj x w := by
    obtain ⟨hwF,hnx⟩ := mem_filter.mp hw
    obtain ⟨hew,hw7,hwx⟩ := mem_filter.mp hwF
    exact ⟨(G.mem_neighborFinset y w).1 hew,hw7,hwx,hnx⟩
  let stem (w : V) (hw : w ∈ N) : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne (data w hw).1.symm (data w hw).2.2.1 (data w hw).1.ne.symm).symm
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.root
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc R.root R.dx R.dy φ
  have stem_ne (w : V) (hw : w ∈ N) : φ.colour (stem w hw) ≠ γ := by
    have hws : w ≠ s := by intro h; have hd := (data w hw).2.1; rw [h] at hd; omega
    exact fun h => φ.proper (stem w hw) R.stem hws
      (h.trans (R.locked φ γ hpx hpy).symm)
  have bad (w : V) (hw : w ∈ N) (hnZ : w ∉ ActualClean G) (hnP : w ∉ ActualFiveReceivers G) :
      ∃ a : LowArm G x y, a.w = w ∧ lowHits G w = {a.z} :=
    nonreceiver_retained_arm hc R.root R.dx R.dy (data w hw).2.1
      (data w hw).1 (data w hw).2.2.1 (data w hw).2.2.2 hnZ hnP
      φ γ hpx hpy (stem w hw) (stem_ne w hw)
  let remote (a : LowArm G x y) (ha : a.w ∈ N) : LockedRemote G x y s a.z :=
    { p := a.w
      px := a.hxw.symm
      ps := by intro h; have hd := (data a.w ha).2.1; rw [h] at hd; omega
      zx := a.hxz.symm
      zy := a.hyz.symm
      zs := by intro h; have hd := a.hz; rw [h] at hd; omega
      dz := a.hz.trans (by decide)
      stem := a.stem
      leg := a.leg }
  let B := N.filter (fun w => w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G)
  let K := N.filter (fun w => ¬ (w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G))
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    by_contra hne
    obtain ⟨hwN,hwZ,hwP⟩ := mem_filter.mp hw
    obtain ⟨hvN,hvZ,hvP⟩ := mem_filter.mp hv
    obtain ⟨a,ha,_⟩ := bad w hwN hwZ hwP
    obtain ⟨b,hb,_⟩ := bad v hvN hvZ hvP
    have haN : a.w ∈ N := ha.symm ▸ hwN
    have hbN : b.w ∈ N := hb.symm ▸ hvN
    let A := remote a haN
    let C := remote b hbN
    have hwa : a.w ≠ b.w := by rw [ha,hb]; exact hne
    have hla := a.colour_leg hc R.root R.dx R.dy φ γ hpx hpy
      (R.remote_stem_ne φ hpx hpy A)
    have hlb := b.colour_leg hc R.root R.dx R.dy φ γ hpx hpy
      (R.remote_stem_ne φ hpx hpy C)
    have hz : a.z ≠ b.z := by
      intro he
      have e : (FanRoot G x y).Adj a.z b.w := he ▸ b.leg
      have hcol : φ.colour e = γ := by simpa [e,he] using hlb
      exact φ.proper a.leg e hwa (hla.trans hcol.symm)
    have h := R.two_remote_capacity hc A C hz
    have hda := a.hz
    have hdb := b.hz
    omega
  have hpart' := card_filter_add_card_filter_not (s := N)
    (fun w => w ∉ ActualClean G ∧ w ∉ ActualFiveReceivers G)
  change B.card + K.card = N.card at hpart'
  have hK : 2 ≤ K.card := by omega
  have hgood (w : V) (hw : w ∈ K) :
      w ∈ N ∧ (w ∈ ActualClean G ∨ w ∈ ActualFiveReceivers G) := by
    obtain ⟨hwN,h⟩ := mem_filter.mp hw
    exact ⟨hwN,by tauto⟩
  have hKsub : K ⊆ (ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨hwN,h⟩ := hgood w hw
    exact mem_filter.mpr ⟨mem_union.mpr h,(data w hwN).1⟩
  have htwo : 2 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y := by
    rw [r35c_neighboursIn_card]
    have h := card_le_card hKsub
    omega
  refine ⟨htwo,?_⟩
  intro hZ
  obtain ⟨w,hwK,hwZ⟩ := exists_mem_notMem_of_card_lt_card
    (show (ActualClean G).card < K.card by omega)
  obtain ⟨hwN,hwG⟩ := hgood w hwK
  have hwP := hwG.resolve_left hwZ
  obtain ⟨_,hw7,u,hu5,hu⟩ := mem_filter.mp hwP
  have huL : u ∈ lowHits G w := by rw [hu]; simp
  have eu := ((mem_lowHits G w u).1 huL).1
  have hux : u ≠ x := by intro h; rw [h] at hu5; have := R.dx; omega
  have huy : u ≠ y := by intro h; rw [h] at hu5; have := R.dy; omega
  have hus : u ≠ s := by intro h; rw [h] at hu5; omega
  have hws : w ≠ s := by intro h; rw [h] at hw7; omega
  let A : LockedRemote G x y s u :=
    ⟨w,(data w hwN).2.2.1,hws,hux,huy,hus,by omega,stem w hwN,
      fanRoot_adj_of_ne eu.symm hux huy⟩
  have hsub : N ⊆ (ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G).filter (G.Adj y) := by
    intro v hv
    refine mem_filter.mpr ⟨?_,(data v hv).1⟩
    by_contra hn
    have hvZ : v ∉ ActualClean G := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have hvP : v ∉ ActualFiveReceivers G := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have hvQ : v ∉ PrivateQuarticSupports G := fun h => hn (mem_union_right _ h)
    obtain ⟨a,ha,hL⟩ := bad v hv hvZ hvP
    have haN : a.w ∈ N := ha.symm ▸ hv
    let C := remote a haN
    have ha3 : G.degree a.z ≤ 3 := by
      by_contra h
      have hd := a.hz
      exact hvQ (mem_filter.mpr ⟨mem_univ _,(data v hv).2.1,a.z,by omega,hL⟩)
    have hza : u ≠ a.z := by intro h; rw [h] at hu5; omega
    have h := R.two_remote_capacity hc A C hza
    omega
  rw [r35c_neighboursIn_card]
  have h := card_le_card hsub
  omega

/-- R66 D.8: the locked six is witnessed by an actual nonfull
neighbour distinct from the two roots. -/
theorem r76_rigid_three_receivers (hc : SevenCritical G)
    {x y s t : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 6) (ht : G.degree t < 7)
    (htx : t ≠ x) (hty : t ≠ y) (f : G.Adj y s) (g : G.Adj s t)
    (hz : (ActualClean G).card ≤ 1) :
    3 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G) y := by
  classical
  have hsx : s ≠ x := by intro h; rw [h] at hs; omega
  let R : LockedRoot G x y s :=
    { root := e
      dx := hx
      dy := hy
      sx := hsx
      stem := (fanRoot_adj_of_ne f.symm hsx f.ne.symm).symm
      locked := fun φ γ hpx hpy => r75_six_stem_rigid hc e hx hy hs ht htx hty φ γ hpx hpy
        ((fanRoot_adj_of_ne f.symm hsx f.ne.symm).symm)
        (fanRoot_adj_of_ne g hsx f.ne.symm) }
  exact (r76_locked_six_receiver_bounds hc R hs).2 hz

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.LockedRoot.two_remote_capacity
#print axioms Main7A2.AuditSpecial.r76_locked_six_receiver_bounds
#print axioms Main7A2.AuditSpecial.r76_rigid_three_receivers
