import Main7A2.R79CSixDensityLocal
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A degree-two owner has two full neighbours; each of those
neighbours has no other nonfull neighbour. -/
theorem two_owner_full (hc : SixCritical G) {a q : V}
    (ha : G.degree a=2) (e : G.Adj a q) : G.degree q=6 := by
  have h := (edge_minimal hc).adj_degree_sum_ge e
  have hcap := hc.degree_le_six q
  omega

theorem two_owner_private (hc : SixCritical G) {a q b : V}
    (ha : G.degree a=2) (e : G.Adj q a) (eb : G.Adj q b)
    (hb : G.degree b<6) : b=a := by
  classical
  by_contra hne
  let T := (G.neighborFinset q).filter (fun v => G.degree v=6 ∧ v≠a)
  have ht := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  change 7≤G.degree a+T.card at ht
  have hsub : T ⊆ ((G.neighborFinset q).erase a).erase b := by
    intro v hv
    obtain ⟨hvN,hv6,hva⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨by intro h; rw [h] at hv6; omega,mem_erase.mpr ⟨hva,hvN⟩⟩
  have hcard := card_le_card hsub
  have haN := (G.mem_neighborFinset q a).2 e
  have hbN := (G.mem_neighborFinset q b).2 eb
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hbN⟩),card_erase_of_mem haN,
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hcap := hc.degree_le_six q
  omega

theorem two_owner_disjoint (hc : SixCritical G) :
    (↑(degreeClass G 2) : Set V).PairwiseDisjoint (fun v => G.neighborFinset v) := by
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro q haq hbq
  have ha2 := (mem_degreeClass G a 2).1 ha
  have hb2 := (mem_degreeClass G b 2).1 hb
  exact hne (two_owner_private hc ha2 ((G.mem_neighborFinset a q).1 haq).symm
    ((G.mem_neighborFinset b q).1 hbq).symm (by omega)).symm

theorem two_support_count (hc : SixCritical G) :
    2*(degreeClass G 2).card ≤ (degreeClass G 6).card := by
  classical
  let A := degreeClass G 2
  let Q := degreeClass G 6
  have hsub : A.biUnion (fun v => G.neighborFinset v) ⊆ Q := by
    intro q hq
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hq
    exact (mem_degreeClass G q 6).2 (two_owner_full hc
      ((mem_degreeClass G a 2).1 ha) ((G.mem_neighborFinset a q).1 he))
  have h := card_le_card hsub
  rw [card_biUnion (two_owner_disjoint hc)] at h
  have hs : (∑ a ∈ A,(G.neighborFinset a).card)=2*A.card := by
    calc
      _ = ∑ _a ∈ A,(2:ℕ) := by
        apply sum_congr rfl
        intro a ha
        rw [SimpleGraph.card_neighborFinset_eq_degree,(mem_degreeClass G a 2).1 ha]
      _ = _ := by simp [mul_comm]
  rw [hs] at h
  exact h

theorem order_layers (hc : SixCritical G) :
    Fintype.card V=(degreeClass G 2).card+(degreeClass G 3).card+
      (degreeClass G 4).card+(degreeClass G 5).card+(degreeClass G 6).card := by
  classical
  have hp (v : V) : (1:ℕ) =
      (if G.degree v=2 then 1 else 0) + (if G.degree v=3 then 1 else 0) +
      (if G.degree v=4 then 1 else 0) + (if G.degree v=5 then 1 else 0) +
      (if G.degree v=6 then 1 else 0) := by
    have h1 := min_degree_two hc v
    have h2 := hc.degree_le_six v
    split_ifs <;> omega
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hp v)
  simp only [sum_add_distrib] at h
  rw [← sum_filter,← sum_filter,← sum_filter,← sum_filter,← sum_filter] at h
  simpa [degreeClass] using h

theorem low_layers (hc : SixCritical G) :
    (LowFour G).card=(degreeClass G 2).card+(degreeClass G 3).card+
      (degreeClass G 4).card := by
  classical
  have hp (v : V) : (if G.degree v≤4 then (1:ℕ) else 0) =
      (if G.degree v=2 then 1 else 0) + (if G.degree v=3 then 1 else 0) +
      (if G.degree v=4 then 1 else 0) := by
    have h1 := min_degree_two hc v
    split_ifs <;> omega
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hp v)
  simp only [sum_add_distrib] at h
  rw [← sum_filter,← sum_filter,← sum_filter,← sum_filter] at h
  simpa [degreeClass,LowFour] using h

theorem bad_density_profile (hc : SixCritical G)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    2≤(LowFour G).card ∧ 4≤(degreeClass G 6).card ∧
      2*(degreeClass G 2).card≤(degreeClass G 6).card := by
  have hlow : 2≤(LowFour G).card := by
    by_contra hn
    have h := density_one_low hc (by omega)
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(LowFour G).card by omega)
  have hv4 := (mem_filter.mp hv).2
  have hq := full_count_low hc v
  exact ⟨hlow,by omega,two_support_count hc⟩

end Main7A2.SixDensityLocal

namespace Main7A2
open SixDensityLocal
universe u
/-- The density contract now quantifies only genuine bad candidates
with at least two low vertices and the VAL full-population constraints. -/
def LMZ18Residual : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], SixCritical H →
    Fintype.card W≤18 → (degreeClass H 6).card≤10 →
    2≤(LowFour H).card → 4≤(degreeClass H 6).card →
    2*(degreeClass H 2).card≤(degreeClass H 6).card →
    2*edgeCount H-5*vertexCount (V := W)≤2 → False

theorem r79c_residual_implies_bounded (h : LMZ18Residual.{u}) : LMZ18Ten.{u} := by
  classical
  intro W _ hn H _ hc hq
  by_contra hbad
  have he : 2*edgeCount H-5*vertexCount (V := W)≤2 := by omega
  obtain ⟨hl,hq4,h2⟩ := bad_density_profile hc he
  exact h W H hc hn hq hl hq4 h2 he

end Main7A2
#print axioms Main7A2.SixDensityLocal.two_owner_full
#print axioms Main7A2.SixDensityLocal.two_owner_private
#print axioms Main7A2.SixDensityLocal.two_owner_disjoint
#print axioms Main7A2.SixDensityLocal.two_support_count
#print axioms Main7A2.SixDensityLocal.order_layers
#print axioms Main7A2.SixDensityLocal.low_layers
#print axioms Main7A2.SixDensityLocal.bad_density_profile
#print axioms Main7A2.r79c_residual_implies_bounded
