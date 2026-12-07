import Main7A2.R57CMinFiveJoint
import Main7A2.AuditR81R66AppendixQClosed
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A triple-five six-root has precisely three other neighbours,
all of degree seven. -/
theorem r58c_triple_six_profile (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (fullNeighbours G s).card = 3 ∧
      ∀ w, G.Adj s w → w ≠ x → w ≠ y → w ≠ z → G.degree w = 7 := by
  classical
  let P := fullNeighbours G s
  let A : Finset V := {x,y,z}
  have hA : A.card = 3 := by simp [A,hxy,hxz,hyz]
  have hdis : Disjoint A P := by
    apply disjoint_left.mpr
    intro w hw hp
    have hd := ((mem_fullNeighbours G s w).1 hp).2
    simp only [A,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> omega
  have hsub : A ∪ P ⊆ G.neighborFinset s := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · simp only [A,mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (G.mem_neighborFinset s _).2 ex
      · exact (G.mem_neighborFinset s _).2 ey
      · exact (G.mem_neighborFinset s _).2 ez
    · exact (G.mem_neighborFinset s w).2 ((mem_fullNeighbours G s w).1 hw).1
  have hc' := card_le_card hsub
  rw [card_union_of_disjoint hdis,hA,SimpleGraph.card_neighborFinset_eq_degree,hs] at hc'
  have hv := hc.vizing_adjacency ex
  have hvsub : (G.neighborFinset s).filter (fun w => G.degree w = 7 ∧ w ≠ x) ⊆ P := by
    intro w hw
    obtain ⟨hwN,hw7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G s w).2 ⟨(G.mem_neighborFinset s w).1 hwN,hw7⟩
  have hh := card_le_card hvsub
  have hP : P.card = 3 := by omega
  have he : A ∪ P = G.neighborFinset s := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hdis,hA,hP,SimpleGraph.card_neighborFinset_eq_degree,hs]
  refine ⟨hP,?_⟩
  intro w ew hwx hwy hwz
  have hm := (G.mem_neighborFinset s w).2 ew
  rw [← he] at hm
  rcases mem_union.mp hm with hm | hm
  · simp [A,hwx,hwy,hwz] at hm
  · exact ((mem_fullNeighbours G s w).1 hm).2

/-- For each actual common-colour deletion all three full neighbours
of the six-root survive as full kernel neighbours. Only VAL and the
previously verified physical single-projection kernel are used. -/
theorem r58c_triple_six_kernel (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7)
    (hcR : c ∈ commonPresent φ) :
    ∃ F ≤ φ.rootedRetention (univ.erase c), EdgeMinimalObstruction F 6 ∧
      F.Adj s x ∧ (∀ w, (φ.rootedRetention (univ.erase c)).degree w ≤ 6) ∧
      ∀ w ∈ fullNeighbours G s, F.Adj s w ∧ F.degree w = 6 := by
  classical
  obtain ⟨hP,hother⟩ := r58c_triple_six_profile hc hs hx hy hz ex ey ez hxy hxz hyz
  obtain ⟨F,hFH,hF,hroot,hslo,hshi,hxlo,hxhi,hsum,hcap,_⟩ :=
    five_six_single_kernel_capacity hc ex hs hx φ c hcR
  have hFG : F ≤ G := hFH.trans (common_retained_le ex φ (univ.erase c))
  have hFcap (w : V) : F.degree w ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := w)).trans (hcap w)
  let T := (F.neighborFinset s).filter (fun w => F.degree w = 6 ∧ w ≠ x)
  have hv := hF.vizing_adjacency hFcap hroot
  have hT : 3 ≤ T.card := by change 7 ≤ F.degree x + T.card at hv; omega
  have hsub : T ⊆ fullNeighbours G s := by
    intro w hw
    obtain ⟨hwN,hw6,hwx⟩ := mem_filter.mp hw
    have hwG := hFG ((F.mem_neighborFinset s w).1 hwN)
    have hd := SimpleGraph.degree_le_of_le hFG (v := w)
    have hwy : w ≠ y := by intro h; subst w; omega
    have hwz : w ≠ z := by intro h; subst w; omega
    exact (mem_fullNeighbours G s w).2 ⟨hwG,hother w hwG hwx hwy hwz⟩
  have he : T = fullNeighbours G s := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨F,hFH,hF,hroot,hcap,?_⟩
  intro w hw
  have hm : w ∈ T := he.symm ▸ hw
  exact ⟨(F.mem_neighborFinset s w).1 (mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩

/-- Both remaining five-legs use exactly the common-present palette,
in every real rooted colouring, not merely in a chosen table. -/
theorem r58c_triple_six_palette (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G s x) 7)
    (f : (FanRoot G s x).Adj s y) (g : (FanRoot G s x).Adj s z) :
    commonPresent φ = {φ.colour f,φ.colour g} := by
  classical
  obtain ⟨_,hother⟩ := r58c_triple_six_profile hc hs hx hy hz ex ey ez hxy hxz hyz
  have hsub : commonPresent φ ⊆ {φ.colour f,φ.colour g} := by
    intro c hcR
    obtain ⟨w,l,hl⟩ := φ.exists_colour_of_not_missing (mem_filter.mp hcR).2.1
    have hwx : w ≠ x := by
      intro h
      subst w
      exact (fanRoot_adj_iff.mp l).2 rfl
    by_cases hwy : w = y
    · subst w
      simp [← hl]
    by_cases hwz : w = z
    · subst w
      simp [← hl]
    have ew := (fanRoot_adj_iff.mp l).1
    have hw7 := hother w ew hwx hwy hwz
    obtain ⟨F,hFH,hF,hroot,hcap,hfull⟩ :=
      r58c_triple_six_kernel hc hs hx hy hz ex ey ez hxy hxz hyz φ c hcR
    have eH := hFH (hfull w ((mem_fullNeighbours G s w).2 ⟨ew,hw7⟩)).1
    rcases eH with ⟨ed,hm⟩ | hr
    · exact False.elim ((mem_erase.mp hm).1 hl)
    · rw [SimpleGraph.edge_adj] at hr
      rcases hr.1 with h | h
      · exact False.elim (hwx h.2)
      · exact False.elim (ex.ne h.1)
  have hcard := commonPresent_card hc ex φ
  have hpair : ({φ.colour f,φ.colour g}:Finset (Fin 7)).card = 2 :=
    card_pair (φ.proper f g hyz)
  exact eq_of_subset_of_card_le hsub (by omega)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r58c_triple_six_profile
#print axioms Main7A2.AuditSpecial.r58c_triple_six_kernel
#print axioms Main7A2.AuditSpecial.r58c_triple_six_palette
