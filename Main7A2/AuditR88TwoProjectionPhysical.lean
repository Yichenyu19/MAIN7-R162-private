import Main7A2.AuditR87NearSixClosed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def Stems (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) : Finset V :=
  (G.neighborFinset s).erase x

def LowLegs (G : SimpleGraph V) [DecidableRel G.Adj] (s x w : V) : Finset V :=
  (G.neighborFinset w).filter (fun z => z ≠ s ∧ z ≠ x ∧ G.degree z ≤ 4)

def Pure (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) : Finset V :=
  (Stems G s x).filter (fun w => G.degree w = 7 ∧ (LowLegs G s x w).card = 0)

def DoubleLow (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) : Finset V :=
  (Stems G s x).filter (fun w => G.degree w = 7 ∧ 2 ≤ (LowLegs G s x w).card)

def NonSix (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) : Finset V :=
  (Stems G s x).filter (fun w => G.degree w ≤ 5)

variable {s x : V}
variable {φ : ProperEdgeColouring (FanRoot G s x) 7} {c : Fin 7}
variable {F : SimpleGraph V} [DecidableRel F.Adj]

theorem good_stem (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    {w : V} (hw : w ∈ GoodSixSlots F s x) :
    w ∈ Stems G s x ∧ 6 ≤ G.degree w := by
  classical
  have hFG : F ≤ G := hFH.trans (common_retained_le e φ _)
  obtain ⟨hwN,hwx,hw6,_⟩ := mem_filter.mp hw
  have he := hFG ((F.mem_neighborFinset s w).1 hwN)
  have hd := SimpleGraph.degree_le_of_le hFG (v := w)
  exact ⟨mem_erase.mpr ⟨hwx,(G.mem_neighborFinset s w).2 he⟩,by omega⟩

theorem good_six_misses (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    {w : V} (hw : w ∈ GoodSixSlots F s x) (hd : G.degree w = 6) :
    φ.Missing w c := by
  by_contra hn
  have he := r85_present_retention_degree e φ c hn
  have hl := SimpleGraph.degree_le_of_le hFH (v := w)
  have hf := (mem_filter.mp hw).2.2.1
  omega

/-- Every original low leg of a good physical support must be
removed by this particular colour. The host star is retained
entirely at a kernel vertex of degree six. -/
theorem good_low_leg_colour (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    {w z : V} (hw : w ∈ GoodSixSlots F s x)
    (hz : z ∈ LowLegs G s x w) :
    φ.colour (fanRoot_adj_of_ne ((G.mem_neighborFinset w z).1 (mem_filter.mp hz).1)
      ((mem_erase.mp (good_stem e hFH hw).1).2 |> fun h => ((G.mem_neighborFinset s w).1 h).ne.symm)
      ((mem_erase.mp (good_stem e hFH hw).1).1)) = c := by
  classical
  let H := φ.rootedRetention (univ.erase c)
  obtain ⟨hzN,hzs,hzx,hzlo⟩ := mem_filter.mp hz
  obtain ⟨hwN,hwx,hw6,hgood⟩ := mem_filter.mp hw
  have hFG : F ≤ G := hFH.trans (common_retained_le e φ _)
  have hws := (hFG ((F.mem_neighborFinset s w).1 hwN)).ne.symm
  let g : (FanRoot G s x).Adj w z :=
    fanRoot_adj_of_ne ((G.mem_neighborFinset w z).1 hzN) hws hwx
  change φ.colour g = c
  by_contra hn
  have hgH : H.Adj w z := .inl ⟨g,mem_erase.mpr ⟨hn,mem_univ _⟩⟩
  have hle := SimpleGraph.degree_le_of_le hFH (v := w)
  change F.degree w ≤ H.degree w at hle
  have hu := hcap w
  change H.degree w ≤ 6 at hu
  have hEq : F.degree w = H.degree w := by omega
  have hgF := AuditTight.star_of_degree_eq hFH hEq hgH
  have hzF := hgood z hzs hzx hgF
  have hzG := SimpleGraph.degree_le_of_le hFG (v := z)
  omega

theorem good_low_legs_le_one (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    {w : V} (hw : w ∈ GoodSixSlots F s x) :
    (LowLegs G s x w).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro z hz t ht
  by_contra hne
  have h1 := good_low_leg_colour e hFH hcap hw hz
  have h2 := good_low_leg_colour e hFH hcap hw ht
  exact φ.proper _ _ hne (h1.trans h2.symm)

theorem double_good_pure (hc : SevenCritical G) (e : G.Adj s x)
    {d : Fin 7} (hcd : c ≠ d)
    {J : SimpleGraph V} [DecidableRel J.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hJH : J ≤ φ.rootedRetention (univ.erase d))
    (hcapc : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    (hcapd : ∀ v, (φ.rootedRetention (univ.erase d)).degree v ≤ 6)
    {w : V} (hw : w ∈ GoodSixSlots F s x) (hw' : w ∈ GoodSixSlots J s x) :
    w ∈ Pure G s x := by
  classical
  have hwG := good_stem e hFH hw
  obtain ⟨hwx,hwN⟩ := mem_erase.mp hwG.1
  have hws := ((G.mem_neighborFinset s w).1 hwN).ne.symm
  have h7 : G.degree w = 7 := by
    by_contra hn
    have hmax := hc.max_degree_le w
    have h6 : G.degree w = 6 := by have := hwG.2; omega
    have hm1 := good_six_misses e hFH hw h6
    have hm2 := good_six_misses e hJH hw' h6
    have hs : ({c,d}:Finset (Fin 7)) ⊆ φ.retainedMissing univ w := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hm1⟩
      · exact mem_filter.mpr ⟨mem_univ _,hm2⟩
    have hcnt := card_le_card hs
    rw [card_pair hcd,remote_missing_card e hws hwx φ,h6] at hcnt
    omega
  refine mem_filter.mpr ⟨hwG.1,h7,?_⟩
  by_contra hn
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have h1 := good_low_leg_colour e hFH hcapc hw hz
  have h2 := good_low_leg_colour e hJH hcapd hw' hz
  exact hcd (h1.symm.trans h2)

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.good_stem
#print axioms Main7A2.AuditSpecial.TwoProjection.good_six_misses
#print axioms Main7A2.AuditSpecial.TwoProjection.good_low_leg_colour
#print axioms Main7A2.AuditSpecial.TwoProjection.good_low_legs_le_one
#print axioms Main7A2.AuditSpecial.TwoProjection.double_good_pure
