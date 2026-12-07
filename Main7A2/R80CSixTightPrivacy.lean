import Main7A2.R79CSixDensityResidual
import Main7A2.AuditRemoteLowArm
import Main7A2.TightRootFullPath
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Full vertices with no neighbour of degree at most four. -/
def CleanSix (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 6).filter (fun q => ∀ a, G.Adj q a → 5 ≤ G.degree a)

def TwoSupports (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 2).biUnion (fun a => G.neighborFinset a)

theorem two_support_mem {q : V} :
    q ∈ TwoSupports G ↔ ∃ a, G.degree a=2 ∧ G.Adj a q := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := mem_biUnion.mp h
    exact ⟨a,(mem_degreeClass G a 2).1 ha,(G.mem_neighborFinset a q).1 e⟩
  · rintro ⟨a,ha,e⟩
    exact mem_biUnion.mpr ⟨a,(mem_degreeClass G a 2).2 ha,(G.mem_neighborFinset a q).2 e⟩

theorem two_support_card (hc : SixCritical G) :
    (TwoSupports G).card=2*(degreeClass G 2).card := by
  unfold TwoSupports
  rw [card_biUnion (two_owner_disjoint hc)]
  calc
    _ = ∑ _a ∈ degreeClass G 2,(2:ℕ) := by
      apply sum_congr rfl
      intro a ha
      rw [SimpleGraph.card_neighborFinset_eq_degree,(mem_degreeClass G a 2).1 ha]
    _ = _ := by simp [mul_comm]

/-- The inherited general tight beta-root theorem gives the LMZ
distance-three restriction at a two-vertex. -/
theorem two_remote_degree (hc : SixCritical G) {a q w z : V}
    (ha : G.degree a=2) (e : G.Adj a q) (f : G.Adj q w)
    (g : G.Adj w z) (haw : a≠w) (haz : a≠z) (hqz : q≠z) :
    5≤G.degree z := by
  have h := AuditBetaPath.tight_path_degree (edge_minimal hc) e ha
    (two_owner_full hc ha e) haw haz hqz f g.symm
  omega

/-- Apart from its owner's other support, all five full neighbours
of a two-support are clean. -/
theorem two_support_clean_row (hc : SixCritical G) {q a : V}
    (ha : G.degree a=2) (e : G.Adj a q) :
    4≤((CleanSix G).filter (G.Adj q)).card := by
  classical
  let N := (G.neighborFinset q).filter (fun w => G.degree w=6 ∧ w≠a)
  let T := G.neighborFinset a
  have hN : 5≤N.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six e.symm
    change 7≤G.degree a+N.card at h
    omega
  have hqT : q∈T := (G.mem_neighborFinset a q).2 e
  have hT : T.card=2 := by rw [SimpleGraph.card_neighborFinset_eq_degree,ha]
  have hsub : N \ (T.erase q) ⊆ (CleanSix G).filter (G.Adj q) := by
    intro w hw
    obtain ⟨hwN,hwT⟩ := mem_sdiff.mp hw
    obtain ⟨hwN',hw6,hwa⟩ := mem_filter.mp hwN
    have eqw := (G.mem_neighborFinset q w).1 hwN'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G w 6).2 hw6,?_⟩,eqw⟩
    intro z ewz
    have haz : a≠z := by
      intro h
      subst z
      exact hwT (mem_erase.mpr ⟨eqw.ne.symm,(G.mem_neighborFinset a w).2 ewz.symm⟩)
    by_cases hqz : q=z
    · rw [← hqz,two_owner_full hc ha e]
      decide
    · exact two_remote_degree hc ha e eqw ewz hwa.symm haz hqz
  have hh := card_le_card hsub
  have hsplit := card_sdiff_add_card_inter N (T.erase q)
  have hi := card_le_card (inter_subset_right : N ∩ T.erase q ⊆ T.erase q)
  rw [card_erase_of_mem hqT,hT] at hi
  omega

theorem two_support_clean_disjoint (hc : SixCritical G) :
    Disjoint (TwoSupports G) (CleanSix G) := by
  apply disjoint_left.mpr
  intro q hq hC
  obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
  have hh := (mem_filter.mp hC).2 a e.symm
  omega

theorem two_support_population (hc : SixCritical G) :
    2*(degreeClass G 2).card+(CleanSix G).card≤(degreeClass G 6).card := by
  have hs : TwoSupports G ∪ CleanSix G ⊆ degreeClass G 6 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp h
      exact (mem_degreeClass G q 6).2 (two_owner_full hc ha e)
    · exact (mem_filter.mp h).1
  have h := card_le_card hs
  rw [card_union_of_disjoint (two_support_clean_disjoint hc),two_support_card hc] at h
  exact h

theorem two_clean_incidence (hc : SixCritical G) :
    8*((degreeClass G 2).card:ℤ)≤6*((CleanSix G).card:ℤ) := by
  have hp (q : V) (hq : q∈TwoSupports G) : (4:ℤ)≤neighboursIn G (CleanSix G) q := by
    obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
    rw [r35c_neighboursIn_card]
    exact_mod_cast two_support_clean_row hc ha e
  have h := sum_le_sum (s := TwoSupports G) hp
  simp only [sum_const,nsmul_eq_mul] at h
  change ((TwoSupports G).card:ℤ)*4≤edgesBetween G (TwoSupports G) (CleanSix G) at h
  have hp' (v : V) (_ : v∈CleanSix G) : neighboursIn G (TwoSupports G) v≤6 := by
    have hh := SixSupport.nin_mono G (subset_univ (TwoSupports G)) v
    rw [neighboursIn_univ] at hh
    have hv := hc.degree_le_six v
    omega
  have h' := sum_le_sum (s := CleanSix G) hp'
  simp only [sum_const,nsmul_eq_mul] at h'
  change edgesBetween G (CleanSix G) (TwoSupports G)≤((CleanSix G).card:ℤ)*6 at h'
  rw [edgesBetween_comm G (CleanSix G) (TwoSupports G)] at h'
  rw [two_support_card hc] at h
  push_cast at h
  omega

theorem two_population_bounded (hc : SixCritical G) (hQ : (degreeClass G 6).card≤10) :
    (degreeClass G 2).card≤3 := by
  have h := two_support_population hc
  have h' := two_clean_incidence hc
  omega

/-- A cubic owner with a five-neighbour has genuinely private
full supports, by the general tight-root four-point path theorem. -/
theorem three_with_five_private (hc : SixCritical G) {a b q z : V}
    (ha : G.degree a=3) (hb : G.degree b=5) (e : G.Adj b a)
    (hq : G.degree q=6) (f : G.Adj a q) (g : G.Adj q z)
    (hz : G.degree z≤4) : z=a := by
  by_contra hza
  have hbq : b≠q := by intro h; rw [h,hq] at hb; omega
  have hbz : b≠z := by intro h; rw [← h,hb] at hz; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  have h := tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable e
    (by omega : G.degree b+G.degree a=6+2) (by omega : G.degree a<6)
    hbq hbz (fun h => hza h.symm) f g.symm φ
  omega

/-- A four-four edge permits only its own two owners at any
full support of an endpoint. -/
theorem four_pair_support_private (hc : SixCritical G) {a b q z : V}
    (ha : G.degree a=4) (hb : G.degree b=4) (e : G.Adj b a)
    (hq : G.degree q=6) (f : G.Adj a q) (g : G.Adj q z)
    (hz : G.degree z≤4) : z=a ∨ z=b := by
  by_contra hn
  push Not at hn
  have hbq : b≠q := by intro h; rw [h,hq] at hb; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  have h := tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable e
    (by omega : G.degree b+G.degree a=6+2) (by omega : G.degree a<6)
    hbq hn.2.symm hn.1.symm f g.symm φ
  omega

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_remote_degree
#print axioms Main7A2.SixDensityLocal.two_support_clean_row
#print axioms Main7A2.SixDensityLocal.two_support_population
#print axioms Main7A2.SixDensityLocal.two_clean_incidence
#print axioms Main7A2.SixDensityLocal.two_population_bounded
#print axioms Main7A2.SixDensityLocal.three_with_five_private
#print axioms Main7A2.SixDensityLocal.four_pair_support_private
