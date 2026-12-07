import Main7.CriticalFlowDescent
import Main7.MatchingDescent

open Classical Finset
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 某个物理顶点集在指定支撑域中的真邻点。 -/
noncomputable def touchedSupports (G : SimpleGraph V) (Q O : Finset V) : Finset V := by
  classical
  exact Q.filter (fun q ↦ ∃ o ∈ O, G.Adj q o)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_touchedSupports {G : SimpleGraph V} {Q O : Finset V} {q : V} :
    q ∈ touchedSupports G Q O ↔ q ∈ Q ∧ ∃ o ∈ O, G.Adj q o := by
  classical
  simp [touchedSupports]

/-- 含有真私人支撑的已匹配遗漏主人。 -/
noncomputable def matchedPrivateOwners (G : SimpleGraph V) (J : G.Subgraph)
    (Q O : Finset V) : Finset V := by
  classical
  exact O.filter (fun o ↦ o ∈ J.verts ∧
    ∃ q ∈ Q, G.Adj q o ∧ ∀ w ∈ O, G.Adj q w → w = o)

@[simp] theorem mem_matchedPrivateOwners {G : SimpleGraph V} {J : G.Subgraph}
    {Q O : Finset V} {o : V} :
    o ∈ matchedPrivateOwners G J Q O ↔ o ∈ O ∧ o ∈ J.verts ∧
      ∃ q ∈ Q, G.Adj q o ∧ ∀ w ∈ O, G.Adj q w → w = o := by
  classical
  simp [matchedPrivateOwners]

/-- 删真匹配时，消失的实际支撑可注入具有私人支撑的已匹配主人。 -/
theorem touchedSupports_deleteMatching_loss {G : SimpleGraph V} {J : G.Subgraph}
    (hJ : J.IsMatching) (Q O : Finset V) :
    (touchedSupports G Q O).card ≤ (touchedSupports (G.deleteEdges J.edgeSet) Q O).card +
      (matchedPrivateOwners G J Q O).card := by
  classical
  let P := touchedSupports G Q O
  let P' := touchedSupports (G.deleteEdges J.edgeSet) Q O
  have hsub : P' ⊆ P := by
    intro q hq
    obtain ⟨hqQ, o, ho, hqo⟩ := mem_touchedSupports.mp hq
    exact mem_touchedSupports.mpr ⟨hqQ, o, ho, (SimpleGraph.deleteEdges_adj.mp hqo).1⟩
  have hlost (q : V) (hq : q ∈ P \ P') :
      ∃ o ∈ O, J.Adj q o ∧ o ∈ matchedPrivateOwners G J Q O := by
    obtain ⟨qP, qnot⟩ := mem_sdiff.mp hq
    obtain ⟨qQ, o, ho, hqo⟩ := mem_touchedSupports.mp qP
    have deleted (w : V) (hw : w ∈ O) (hqw : G.Adj q w) : J.Adj q w := by
      by_contra hnot
      have he : (G.deleteEdges J.edgeSet).Adj q w :=
        SimpleGraph.deleteEdges_adj.mpr
          ⟨hqw, fun hmem ↦ hnot (SimpleGraph.Subgraph.mem_edgeSet.mp hmem)⟩
      exact qnot (mem_touchedSupports.mpr ⟨qQ, w, hw, he⟩)
    have e := deleted o ho hqo
    refine ⟨o, ho, e, mem_matchedPrivateOwners.mpr ⟨ho, e.symm.fst_mem, q, qQ, hqo, ?_⟩⟩
    exact fun w hw hqw ↦ hJ.eq_of_adj_left (deleted w hw hqw) e
  let owner (q : V) := if hq : q ∈ P \ P' then (hlost q hq).choose else q
  have hone (q : V) (hq : q ∈ P \ P') : J.Adj q (owner q) :=
    by simpa only [owner, dite_eq_left hq] using (hlost q hq).choose_spec.2.1
  have hmap : ∀ q ∈ P \ P', owner q ∈ matchedPrivateOwners G J Q O :=
    fun q hq ↦ by simpa only [owner, dite_eq_left hq] using (hlost q hq).choose_spec.2.2
  have hinj : Set.InjOn owner (↑(P \ P') : Set V) := by
    intro q hq r hr eq
    have eq' : J.Adj r (owner q) := eq ▸ hone r hr
    exact hJ.eq_of_adj_left (hone q hq).symm eq'.symm
  have hcard := Finset.card_le_card_of_injOn owner hmap hinj
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  change P.card ≤ P'.card + (matchedPrivateOwners G J Q O).card
  omega

variable {F H : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel H.Adj]

/-- 核的支撑是其实际非孤立顶点集。 -/
noncomputable def supportVertices (F : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter (· ∈ F.support)

omit [DecidableEq V] in
@[simp] theorem mem_supportVertices {F : SimpleGraph V} {v : V} :
    v ∈ supportVertices F ↔ v ∈ F.support := by
  classical
  simp [supportVertices]

/-- 被真核遗漏的原低点。 -/
noncomputable def omittedOwners (F : SimpleGraph V) (L : Finset V) : Finset V :=
  L \ supportVertices F

private theorem edge_degree_le_erased (hle : F ≤ H) {v w : V}
    (he : H.Adj v w) (hn : ¬ F.Adj v w) : F.degree v + 1 ≤ H.degree v := by
  classical
  have hsub : F.neighborFinset v ⊆ (H.neighborFinset v).erase w := by
    intro z hz
    have h : F.Adj v z := (F.mem_neighborFinset v z).mp hz
    exact Finset.mem_erase.mpr ⟨fun e ↦ hn (e ▸ h), (H.mem_neighborFinset v z).mpr (hle h)⟩
  have hc := Finset.card_le_card hsub
  have hcard := Finset.card_erase_add_one ((H.mem_neighborFinset v w).mpr he)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hc hcard
  omega

private theorem retains_star_except_one (hle : F ≤ H) {v w z : V}
    (he : H.Adj v w) (hn : ¬ F.Adj v w)
    (hdeg : F.degree v + 1 = H.degree v) (hz : H.Adj v z) (hzw : z ≠ w) : F.Adj v z := by
  classical
  have hsub : F.neighborFinset v ⊆ (H.neighborFinset v).erase w := by
    intro u hu
    have h : F.Adj v u := (F.mem_neighborFinset v u).mp hu
    exact Finset.mem_erase.mpr ⟨fun e ↦ hn (e ▸ h), (H.mem_neighborFinset v u).mpr (hle h)⟩
  have hcard := Finset.card_erase_add_one ((H.mem_neighborFinset v w).mpr he)
  have hEq : F.neighborFinset v = (H.neighborFinset v).erase w := by
    apply Finset.eq_of_subset_of_card_le hsub
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard ⊢
    omega
  apply (F.mem_neighborFinset v z).mp
  rw [hEq]
  exact Finset.mem_erase.mpr ⟨hzw, (H.mem_neighborFinset v z).mpr hz⟩

private noncomputable def kernelRow (F : SimpleGraph V) [DecidableRel F.Adj]
    (base : ℤ) (v : V) : ℤ := by
  classical
  exact if v ∈ supportVertices F then (F.degree v : ℤ) - base else 0

private noncomputable def upperRow (H : SimpleGraph V) [DecidableRel H.Adj]
    (base : ℤ) (O P : Finset V) (v : V) : ℤ :=
  (if v ∈ O then 0 else (H.degree v : ℤ) - base) - (if v ∈ P then 1 else 0)

private theorem inducedExcess_support_eq_sum_kernelRow (F : SimpleGraph V)
    [DecidableRel F.Adj] (base : ℤ) :
    inducedExcess F base (supportVertices F) = ∑ v : V, kernelRow F base v := by
  classical
  unfold inducedExcess kernelRow
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  have hsum := neighboursIn_sdiff_add F (Finset.subset_univ (supportVertices F)) v
  rw [neighboursIn_univ] at hsum
  have hz : neighboursIn F (univ \ supportVertices F) v = 0 := by
    unfold neighboursIn
    apply Finset.sum_eq_zero
    intro w hw
    rw [ite_eq_right]
    exact fun e ↦ (mem_sdiff.mp hw).2 (mem_supportVertices.mpr e.right_mem_support)
  lia

private theorem sum_upperRow (H : SimpleGraph V) [DecidableRel H.Adj]
    (base : ℤ) (O P : Finset V) :
    (∑ v : V, upperRow H base O P v) =
      inducedExcess H base univ + (∑ v ∈ O, (base - (H.degree v : ℤ))) - (P.card : ℤ) := by
  classical
  have hp : (∑ v : V, if v ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have ho :
      (∑ v : V, if v ∈ O then (base - (H.degree v : ℤ)) else 0) =
        ∑ v ∈ O, (base - (H.degree v : ℤ)) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold upperRow inducedExcess
  simp only [neighboursIn_univ]
  rw [Finset.sum_sub_distrib, hp, ← ho, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ O <;> simp [hv]

private theorem kernelRow_le_upperRow (hle : F ≤ H) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L) (v : V) :
    kernelRow F base v ≤ upperRow H base (omittedOwners F L)
      (touchedSupports H Q (omittedOwners F L)) v := by
  classical
  let O := omittedOwners F L
  let P := touchedSupports H Q O
  change kernelRow F base v ≤ upperRow H base O P v
  by_cases ho : v ∈ O
  · have hvL := (mem_sdiff.mp ho).1
    have hnot := (mem_sdiff.mp ho).2
    have hq : v ∉ P := fun h ↦ (Finset.disjoint_left.mp hQL) (mem_touchedSupports.mp h).1 hvL
    simp [kernelRow, upperRow, ho, hnot, hq]
  · by_cases hs : v ∈ supportVertices F
    · by_cases hp : v ∈ P
      · obtain ⟨_, w, hwo, hvw⟩ := mem_touchedSupports.mp hp
        have hn : ¬ F.Adj v w := fun e ↦
          (mem_sdiff.mp hwo).2 (mem_supportVertices.mpr e.right_mem_support)
        have hdeg := edge_degree_le_erased hle hvw hn
        simp only [kernelRow, upperRow, ho, hp, hs, ite_true, ite_false]
        omega
      · have hdeg := SimpleGraph.degree_le_of_le (v := v) hle
        simp only [kernelRow, upperRow, ho, hp, hs, ite_true, ite_false, sub_zero]
        omega
    · by_cases hp : v ∈ P
      · have hdeg := hqdeg v (mem_touchedSupports.mp hp).1
        simp [kernelRow, upperRow, ho, hp, hs, hdeg]
      · have hn : v ∉ L := fun h ↦ ho (mem_sdiff.mpr ⟨h, hs⟩)
        have hdeg := hmin v hn
        simp only [kernelRow, upperRow, ho, hp, hs, ite_false, sub_zero]
        omega

/-- 从真核遗漏的低主人付款。触到至少一个遗漏主人的每个原满支撑至多留下基线度数。 -/
theorem omittedOwners_kernel_bound (hle : F ≤ H) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L) :
    let O := omittedOwners F L
    inducedExcess F base (supportVertices F) + ((touchedSupports H Q O).card : ℤ) ≤
      inducedExcess H base univ + ∑ v ∈ O, (base - (H.degree v : ℤ)) := by
  classical
  dsimp only
  have h := Finset.sum_le_sum (s := (univ : Finset V))
    (fun v _ ↦ kernelRow_le_upperRow hle base Q L hqdeg hmin hQL v)
  rw [← inducedExcess_support_eq_sum_kernelRow F base, sum_upperRow] at h
  omega


private theorem kernelRow_eq_upperRow_of_bound_eq (hle : F ≤ H) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L)
    (heq : inducedExcess F base (supportVertices F) +
      ((touchedSupports H Q (omittedOwners F L)).card : ℤ) =
      inducedExcess H base univ + ∑ v ∈ omittedOwners F L, (base - (H.degree v : ℤ)))
    (v : V) :
    kernelRow F base v = upperRow H base (omittedOwners F L)
      (touchedSupports H Q (omittedOwners F L)) v := by
  classical
  let O := omittedOwners F L
  let P := touchedSupports H Q O
  have heqSum : (∑ w : V, kernelRow F base w) = ∑ w : V, upperRow H base O P w := by
    rw [← inducedExcess_support_eq_sum_kernelRow F base, sum_upperRow]
    change inducedExcess F base (supportVertices F) =
      inducedExcess H base univ + (∑ w ∈ O, (base - (H.degree w : ℤ))) - (P.card : ℤ)
    change inducedExcess F base (supportVertices F) + (P.card : ℤ) =
      inducedExcess H base univ + ∑ w ∈ O, (base - (H.degree w : ℤ)) at heq
    linarith
  by_contra hn
  have hv := kernelRow_le_upperRow hle base Q L hqdeg hmin hQL v
  have hlt : (∑ w : V, kernelRow F base w) < ∑ w : V, upperRow H base O P w :=
    Finset.sum_lt_sum (fun w _ ↦ kernelRow_le_upperRow hle base Q L hqdeg hmin hQL w)
      ⟨v, mem_univ _, lt_of_le_of_ne hv hn⟩
  exact (ne_of_lt hlt) heqSum

/-- 余差取等时，未触到遗漏主人的每个真满支撑都进入核，仍保持原度。 -/
theorem untouchedSupport_full_of_omittedOwners_eq (hle : F ≤ H) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L)
    (heq : inducedExcess F base (supportVertices F) +
      ((touchedSupports H Q (omittedOwners F L)).card : ℤ) =
      inducedExcess H base univ + ∑ v ∈ omittedOwners F L, (base - (H.degree v : ℤ)))
    {v : V} (hv : v ∈ Q) (hn : v ∉ touchedSupports H Q (omittedOwners F L)) :
    v ∈ supportVertices F ∧ F.degree v = H.degree v := by
  classical
  have ho : v ∉ omittedOwners F L := fun h ↦
    (Finset.disjoint_left.mp hQL) hv (mem_sdiff.mp h).1
  have h := kernelRow_eq_upperRow_of_bound_eq hle base Q L hqdeg hmin hQL heq v
  have hd := hqdeg v hv
  simp only [upperRow, hn, ho, ite_false, sub_zero, hd, add_sub_cancel_left] at h
  by_cases hs : v ∈ supportVertices F <;> simp [kernelRow, hs] at h ⊢
  omega

/-- 余差取等时，在核内的点必须保留所有通向未遗漏顶点的原边。 -/
theorem retains_non_omitted_stars_of_omittedOwners_eq (hle : F ≤ H) (base : ℤ)
    (Q L : Finset V) (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L)
    (heq : inducedExcess F base (supportVertices F) +
      ((touchedSupports H Q (omittedOwners F L)).card : ℤ) =
      inducedExcess H base univ + ∑ v ∈ omittedOwners F L, (base - (H.degree v : ℤ)))
    {v w : V} (hv : v ∈ supportVertices F) (hw : w ∉ omittedOwners F L)
    (e : H.Adj v w) : F.Adj v w := by
  classical
  have ho : v ∉ omittedOwners F L := fun h ↦ (mem_sdiff.mp h).2 hv
  have h := kernelRow_eq_upperRow_of_bound_eq hle base Q L hqdeg hmin hQL heq v
  by_cases hp : v ∈ touchedSupports H Q (omittedOwners F L)
  · obtain ⟨_, z, hz, ez⟩ := mem_touchedSupports.mp hp
    have hn : ¬ F.Adj v z := fun f ↦
      (mem_sdiff.mp hz).2 (mem_supportVertices.mpr f.right_mem_support)
    have hdeg : F.degree v + 1 = H.degree v := by
      simp [kernelRow, upperRow, hv, ho, hp] at h
      omega
    exact retains_star_except_one hle ez hn hdeg e fun eq ↦ hw (eq.symm ▸ hz)
  · by_contra hn
    have hc := edge_degree_le_erased hle e hn
    simp [kernelRow, upperRow, hv, ho, hp] at h
    omega

/-- 全部非空低岸都严格支付且真核至少达到宿主密度时，核若存在便是整个余图。 -/
theorem eq_host_of_strict_omittedOwners (hle : F ≤ H) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, (H.degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ (H.degree v : ℤ)) (hQL : Disjoint Q L)
    (hdom : ∀ v ∉ Q, ∃ q ∈ Q, H.Adj q v)
    (hstrict : ∀ O : Finset V, O ⊆ L → O.Nonempty →
      (∑ v ∈ O, (base - (H.degree v : ℤ))) < ((touchedSupports H Q O).card : ℤ))
    (hdensity : inducedExcess H base univ ≤ inducedExcess F base (supportVertices F)) :
    F = H := by
  classical
  let O := omittedOwners F L
  have hb := omittedOwners_kernel_bound hle base Q L hqdeg hmin hQL
  change inducedExcess F base (supportVertices F) + ((touchedSupports H Q O).card : ℤ) ≤
    inducedExcess H base univ + ∑ v ∈ O, (base - (H.degree v : ℤ)) at hb
  have hO : O = ∅ := by
    by_contra hn
    have h := hstrict O Finset.sdiff_subset (Finset.nonempty_iff_ne_empty.mpr hn)
    linarith
  have hP : touchedSupports H Q O = ∅ := by
    ext v
    simp [hO]
  have he : inducedExcess F base (supportVertices F) + ((touchedSupports H Q O).card : ℤ) =
      inducedExcess H base univ + ∑ v ∈ O, (base - (H.degree v : ℤ)) := by
    rw [hP, hO] at hb ⊢
    simp only [Finset.card_empty, Nat.cast_zero, add_zero, Finset.sum_empty] at hb ⊢
    exact le_antisymm hb hdensity
  have hstar {v w : V} (hv : v ∈ supportVertices F) (e : H.Adj v w) : F.Adj v w :=
    retains_non_omitted_stars_of_omittedOwners_eq hle base Q L hqdeg hmin hQL he hv
      (by change w ∉ O; simp [hO]) e
  have hq (v : V) (hv : v ∈ Q) : v ∈ supportVertices F :=
    (untouchedSupport_full_of_omittedOwners_eq hle base Q L hqdeg hmin hQL he hv
      (by change v ∉ touchedSupports H Q O; simp [hP])).1
  have hall (v : V) : v ∈ supportVertices F := by
    by_cases hv : v ∈ Q
    · exact hq v hv
    · obtain ⟨q, hmem, e⟩ := hdom v hv
      exact mem_supportVertices.mpr (hstar (hq q hmem) e).right_mem_support
  exact le_antisymm hle (fun v _ e ↦ hstar (hall v) e)

/-- 实际近完美匹配的余图排核后，把匹配用一种新颜色逐边补回。 -/
theorem hasKColouring_of_matching_and_strict_omittedOwners
    {G : SimpleGraph V} {J : G.Subgraph} (hJ : J.IsMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (colours : ℕ) (base : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, ((G.deleteEdges J.edgeSet).degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ ((G.deleteEdges J.edgeSet).degree v : ℤ))
    (hQL : Disjoint Q L)
    (hdom : ∀ v ∉ Q, ∃ q ∈ Q, (G.deleteEdges J.edgeSet).Adj q v)
    (hstrict : ∀ O : Finset V, O ⊆ L → O.Nonempty →
      (∑ v ∈ O, (base - ((G.deleteEdges J.edgeSet).degree v : ℤ))) <
        ((touchedSupports (G.deleteEdges J.edgeSet) Q O).card : ℤ))
    (hbound : ∀ F : SimpleGraph V, F ≤ G.deleteEdges J.edgeSet →
      EdgeMinimalObstruction F colours →
      inducedExcess (G.deleteEdges J.edgeSet) base univ ≤
        inducedExcess F base (supportVertices F))
    (hnot : ¬ EdgeMinimalObstruction (G.deleteEdges J.edgeSet) colours) :
    HasKColouring G (colours + 1) := by
  classical
  by_contra hn
  obtain ⟨F, hle, hF⟩ := exists_obstruction_deleteMatching hJ hn
  have he := eq_host_of_strict_omittedOwners hle base Q L hqdeg hmin hQL hdom hstrict
    (hbound F hle hF)
  exact hnot (he ▸ hF)


/-- 原图的私人支撑预算若有严格余量，删真匹配后每个非空遗漏集仍严格支付。 -/
theorem strict_omittedOwners_of_private_budget {G : SimpleGraph V} {J : G.Subgraph}
    (hJ : J.IsMatching) [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (base : ℤ) (Q L : Finset V)
    (hbudget : ∀ O : Finset V, O ⊆ L → O.Nonempty →
      (∑ v ∈ O, (base - ((G.deleteEdges J.edgeSet).degree v : ℤ))) +
        ((matchedPrivateOwners G J Q O).card : ℤ) < ((touchedSupports G Q O).card : ℤ)) :
    ∀ O : Finset V, O ⊆ L → O.Nonempty →
      (∑ v ∈ O, (base - ((G.deleteEdges J.edgeSet).degree v : ℤ))) <
        ((touchedSupports (G.deleteEdges J.edgeSet) Q O).card : ℤ) := by
  intro O hOL hO
  have h := touchedSupports_deleteMatching_loss hJ Q O
  have hc : ((touchedSupports G Q O).card : ℤ) ≤
      ((touchedSupports (G.deleteEdges J.edgeSet) Q O).card : ℤ) +
        ((matchedPrivateOwners G J Q O).card : ℤ) := by exact_mod_cast h
  have hb := hbudget O hOL hO
  omega

/-- 宿主总余荷低于真核下界时，任何非负遗漏预算都足以排核并恢复整图的颜色。 -/
theorem hasKColouring_of_matching_and_omittedOwners_at_lt
    {G : SimpleGraph V} {J : G.Subgraph} (hJ : J.IsMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (colours : ℕ) (base threshold : ℤ) (Q L : Finset V)
    (hqdeg : ∀ v ∈ Q, ((G.deleteEdges J.edgeSet).degree v : ℤ) = base + 1)
    (hmin : ∀ v ∉ L, base ≤ ((G.deleteEdges J.edgeSet).degree v : ℤ))
    (hQL : Disjoint Q L)
    (hpay : ∀ O : Finset V, O ⊆ L →
      (∑ v ∈ O, (base - ((G.deleteEdges J.edgeSet).degree v : ℤ))) ≤
        ((touchedSupports (G.deleteEdges J.edgeSet) Q O).card : ℤ))
    (hglobal : inducedExcess (G.deleteEdges J.edgeSet) base univ < threshold)
    (hbound : ∀ F : SimpleGraph V, F ≤ G.deleteEdges J.edgeSet →
      EdgeMinimalObstruction F colours → threshold ≤ inducedExcess F base (supportVertices F)) :
    HasKColouring G (colours + 1) := by
  classical
  by_contra hn
  obtain ⟨F, hle, hF⟩ := exists_obstruction_deleteMatching hJ hn
  have h := omittedOwners_kernel_bound hle base Q L hqdeg hmin hQL
  have hp := hpay (omittedOwners F L) Finset.sdiff_subset
  have hb := hbound F hle hF
  dsimp only at h
  omega

end Main7
