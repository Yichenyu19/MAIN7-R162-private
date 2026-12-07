import Main7.CriticalProjection
import Main7.KernelSupport
import Main7.StableJointBridge

set_option linter.unusedSectionVars true

open Finset
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V]

/-- 实际六临界图的接口。 -/
structure SixCritical (F : SimpleGraph V) [DecidableRel F.Adj] : Prop where
  connected : F.Connected
  degree_le_six : ∀ v, F.degree v ≤ 6
  has_degree_six : ∃ v, F.degree v = 6
  no_six_colour : ¬ HasKColouring F 6
  edge_deletion_six_colour :
    ∀ {v w : V}, F.Adj v w →
      HasKColouring (F.deleteEdges ({s(v, w)} : Set (Sym2 V))) 6

theorem EdgeMinimalObstruction.sixCritical_induce_support
    [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] [Fintype F.support] [DecidableRel (F.induce F.support).Adj]
    (hF : EdgeMinimalObstruction F 6) (hcap : ∀ v, F.degree v ≤ 6) :
    SixCritical (F.induce F.support) := by
  obtain ⟨v, hv, w, hvw⟩ := hF.has_nonisolated_full_vertex hcap
  refine
    { connected := hF.induce_support_connected
      degree_le_six := fun u ↦ (induce_support_degree_eq u).trans_le (hcap u)
      has_degree_six := ⟨⟨v, hvw.left_mem_support⟩, (induce_support_degree_eq _).trans hv⟩
      no_six_colour := hF.induce_support.uncolourable
      edge_deletion_six_colour := fun e ↦ hF.induce_support.colour_delete_edge e }

theorem inducedExcess_univ_eq_twice_edges_sub
    (F : SimpleGraph V) [DecidableEq V] [DecidableRel F.Adj] (base : ℤ) :
    inducedExcess F base univ = 2 * edgeCount F - base * vertexCount (V := V) := by
  unfold inducedExcess edgeCount vertexCount
  simp only [neighboursIn_univ, Finset.sum_sub_distrib]
  have hsum : (∑ v : V, (F.degree v : ℤ)) = (2 * F.edgeFinset.card : ℤ) := by
    exact_mod_cast F.sum_degrees_eq_twice_card_edges
  rw [hsum]
  simp [mul_comm]

theorem inducedExcess_support_eq_induce_univ [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    [Fintype F.support] [DecidableRel (F.induce F.support).Adj] (base : ℤ) :
    inducedExcess F base (supportVertices F) =
      inducedExcess (F.induce F.support) base univ := by
  classical
  have hneigh (v : V) : neighboursIn F (supportVertices F) v = (F.degree v : ℤ) := by
    rw [← neighboursIn_univ]
    unfold neighboursIn
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    exact ite_eq_right (fun e ↦ hw (mem_supportVertices.mpr e.right_mem_support))
  unfold inducedExcess
  simp only [hneigh, neighboursIn_univ, induce_support_degree_eq]
  exact Finset.sum_subtype (supportVertices F) (fun _ ↦ mem_supportVertices)
    (fun v ↦ (F.degree v : ℤ) - base)

section Matching

variable [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}

theorem degree_deletePerfectMatching (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj] (v : V) :
    (G.deleteEdges J.edgeSet).degree v + 1 = G.degree v := by
  obtain ⟨w, h, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hJ) v
  exact degree_deleteMatching_at hJ.1 h

theorem inducedExcess_deletePerfectMatching_eq_defect (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj] :
    inducedExcess (G.deleteEdges J.edgeSet) 5 univ = defectSum G := by
  unfold inducedExcess defectSum
  apply Finset.sum_congr rfl
  intro v _
  simp only [neighboursIn_univ]
  have h := degree_deletePerfectMatching hJ v
  omega

/-- 对任意实际遗漏集合，互异保留边的另一端均属于其真实支撑集合。 -/
theorem card_le_touchedSupports_of_injective {H : SimpleGraph V} {A Q : Finset V}
    (f : ↥A → ↥Q) (hinj : Function.Injective f)
    (hedge : ∀ v : ↥A, H.Adj (f v : V) (v : V)) {X : Finset V} (hX : X ⊆ A) :
    X.card ≤ (touchedSupports H Q X).card := by
  classical
  let lift (x : ↥X) : ↥A := ⟨x.val, hX x.property⟩
  let dest (x : ↥X) : ↥(touchedSupports H Q X) :=
    ⟨(f (lift x)).val, mem_touchedSupports.mpr
      ⟨(f (lift x)).property, x.val, x.property, hedge (lift x)⟩⟩
  have hdest : Function.Injective dest := by
    intro x y he
    apply Subtype.ext
    have h : (f (lift x) : V) = (f (lift y) : V) :=
      congrArg (fun z : ↥(touchedSupports H Q X) ↦ (z : V)) he
    exact congrArg (fun z : ↥A ↦ (z : V)) (hinj (Subtype.ext h))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective dest hdest

/-- 此输入量化实际六临界图，并直接采用其边数、点数和满度点数。 -/
def SmallSixCriticalDensity (U : Type*) [Fintype U] (q : ℕ) : Prop :=
  ∀ (F : SimpleGraph U) [DecidableRel F.Adj], SixCritical F →
    (univ.filter (fun v ↦ F.degree v = 6)).card ≤ q →
    3 ≤ 2 * edgeCount F - 5 * vertexCount (V := U)

/-- 六度真核哪些点可能满度，由原图的七度集限制。 -/
theorem card_six_induce_support_le_card_seven
    (hG : SevenCritical G) (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj] {F : SimpleGraph V} [DecidableRel F.Adj]
    [Fintype F.support] [DecidableRel (F.induce F.support).Adj]
    (hF : F ≤ G.deleteEdges J.edgeSet) :
    (univ.filter (fun v : F.support ↦ (F.induce F.support).degree v = 6)).card ≤
      (univ.filter (fun v : V ↦ G.degree v = 7)).card := by
  classical
  let L := univ.filter (fun v : F.support ↦ (F.induce F.support).degree v = 6)
  let Q := univ.filter (fun v : V ↦ G.degree v = 7)
  change L.card ≤ Q.card
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
  intro v hv
  have hvf := (Finset.mem_filter.mp hv).2
  rw [induce_support_degree_eq] at hvf
  have hd := degree_deletePerfectMatching hJ (v : V)
  have hle : F.degree v ≤ (G.deleteEdges J.edgeSet).degree v :=
    SimpleGraph.degree_le_of_le hF
  have hc := hG.max_degree_le v
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- D5 的真图接线。独立输入分别为实际完美匹配、保留边付款及小满点六临界密度。 -/
theorem no_sevenCritical_of_min_five_perfect_payment
    (hG : SevenCritical G) (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) (hS : defectSum G ≤ 2) (q : ℕ)
    (hQ : (univ.filter (fun v ↦ G.degree v = 7)).card ≤ q)
    (f : ↥(univ.filter (fun v ↦ G.degree v = 5)) →
      ↥(univ.filter (fun v ↦ G.degree v = 7))) (hinj : Function.Injective f)
    (hedge : ∀ v, (G.deleteEdges J.edgeSet).Adj (f v : V) (v : V))
    (density : ∀ (F : SimpleGraph V), ∀ [Fintype F.support],
      SmallSixCriticalDensity F.support q) :
    False := by
  classical
  let H := G.deleteEdges J.edgeSet
  let A := univ.filter (fun v ↦ G.degree v = 5)
  let Q := univ.filter (fun v ↦ G.degree v = 7)
  have hfull (v : V) (hv : v ∈ Q) : (H.degree v : ℤ) = 5 + 1 := by
    have hd : H.degree v + 1 = G.degree v := degree_deletePerfectMatching hJ v
    have hv' := (Finset.mem_filter.mp hv).2
    omega
  have hnonlow (v : V) (hv : v ∉ A) : 5 ≤ (H.degree v : ℤ) := by
    have hd : H.degree v + 1 = G.degree v := degree_deletePerfectMatching hJ v
    have hv' : G.degree v ≠ 5 := fun h ↦ hv (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    have hvmin := hmin v
    omega
  have hdisj : Disjoint Q A := by
    rw [Finset.disjoint_left]
    intro v hvQ hvA
    have h1 := (Finset.mem_filter.mp hvQ).2
    have h2 := (Finset.mem_filter.mp hvA).2
    omega
  have hpay (X : Finset V) (hX : X ⊆ A) :
      (∑ v ∈ X, (5 - (H.degree v : ℤ))) ≤ (touchedSupports H Q X).card := by
    have hrow (v : V) (hv : v ∈ X) : (5 - (H.degree v : ℤ)) = 1 := by
      have hd : H.degree v + 1 = G.degree v := degree_deletePerfectMatching hJ v
      have hv' := (Finset.mem_filter.mp (hX hv)).2
      omega
    have hcard := card_le_touchedSupports_of_injective f hinj hedge hX
    rw [Finset.sum_congr rfl hrow]
    simpa using (show (X.card : ℤ) ≤ ((touchedSupports H Q X).card : ℤ) by exact_mod_cast hcard)
  have hresidue : inducedExcess H 5 univ < 3 :=
    (inducedExcess_deletePerfectMatching_eq_defect hJ).trans_lt (by omega)
  apply hG.no_seven_colour
  apply hasKColouring_of_matching_and_omittedOwners_at_lt hJ.1 6 5 3 Q A hfull
    hnonlow hdisj hpay hresidue
  intro F hFle hF
  let : DecidableRel F.Adj := Classical.decRel _
  let : Fintype F.support := Fintype.ofFinite _
  let : DecidableRel (F.induce F.support).Adj := Classical.decRel _
  have hcap (v : V) : F.degree v ≤ 6 := by
    have hle : F.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hFle
    have hd : H.degree v + 1 = G.degree v := degree_deletePerfectMatching hJ v
    have hc := hG.max_degree_le v
    omega
  have hb := density F (F.induce F.support) (hF.sixCritical_induce_support hcap)
    ((card_six_induce_support_le_card_seven hG hJ hFle).trans hQ)
  rw [inducedExcess_support_eq_induce_univ, inducedExcess_univ_eq_twice_edges_sub]
  exact hb

end Matching

end Main7

