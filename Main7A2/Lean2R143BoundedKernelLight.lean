import Main7.DeliveryBridgeD5
import Main7.CriticalFlowDescent

/-! R143 light migration of the R82/R83 integer support and R92 bounded
kernel proof bodies. The exact bounded density assertion is an explicit
parameter, not an axiom. No legacy certificate imports are needed. -/
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean2R143.KernelLight
universe u
def BoundedDensity : Prop :=
  ∀ (W : Type u) [Fintype W], Fintype.card W ≤ 18 → SmallSixCriticalDensity W 10
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem neighboursIn_card (A : Finset V) (v : V) :
    neighboursIn H A v = ((A.filter (H.Adj v)).card : ℤ) := by
  simp [Main7.neighboursIn]

def Q : Finset V := univ.filter (fun v => H.degree v = 6)
def support (X : Finset V) : Finset V := (Q H).filter (fun q => ∃ x ∈ X, H.Adj q x)
def Capacity : Prop :=
  ∀ X : Finset V, Disjoint X (Q H) →
    (∑ v ∈ X, (5-(H.degree v:ℤ))) ≤ ((support H X).card:ℤ)

theorem nin_nonneg (A : Finset V) (v : V) : 0 ≤ neighboursIn H A v := by
  rw [neighboursIn_card]
  positivity

theorem nin_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    neighboursIn H A v ≤ neighboursIn H B v := by
  rw [neighboursIn_card,neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset_filter _ h)

theorem edges_mono {A B C D : Finset V} (h : A ⊆ B) (h' : C ⊆ D) :
    edgesBetween H A C ≤ edgesBetween H B D := by
  unfold edgesBetween
  calc
    _ ≤ ∑ v ∈ A, neighboursIn H D v := sum_le_sum (fun v _ => nin_mono H h' v)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun v _ _ => nin_nonneg H D v)

/-- Exact split of the deleted shore into full vertices and nonfull debt. -/
theorem cut_split (U : Finset V) :
    cutPayment H 5 U =
      (((U ∩ Q H).card):ℤ) - (∑ v ∈ U \ Q H, (5-(H.degree v:ℤ))) +
        edgesBetween H U (univ \ U) := by
  classical
  have hA : U ∩ Q H ⊆ U := inter_subset_left
  have hX : U \ (U ∩ Q H) = U \ Q H := by ext v; simp
  have hs := sum_sdiff (f := fun v => (H.degree v:ℤ)-5) hA
  rw [hX] at hs
  have hfull : (∑ v ∈ U ∩ Q H, ((H.degree v:ℤ)-5)) = ((U ∩ Q H).card:ℤ) := by
    calc
      _ = ∑ v ∈ U ∩ Q H, (1:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have hd := (mem_filter.mp (mem_inter.mp hv).2).2
        simp [hd]
      _ = _ := by simp
  rw [hfull] at hs
  unfold cutPayment
  rw [← hs]
  have hneg : (∑ v ∈ U \ Q H, ((H.degree v:ℤ)-5)) = -(∑ v ∈ U \ Q H, (5-(H.degree v:ℤ))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [hneg]
  ring

/-- Integer support capacity controls every actual physical cut.
The residual full--full boundary is explicitly retained. -/
theorem cut_full_boundary (hC : Capacity H) (U : Finset V) :
    edgesBetween H (Q H \ U) (U ∩ Q H) ≤ cutPayment H 5 U := by
  classical
  let A := U ∩ Q H
  let X := U \ Q H
  let B := (support H X) \ U
  let K := Q H \ U
  let W := univ \ U
  have hX : Disjoint X (Q H) := by
    apply disjoint_left.mpr
    intro v hv hq
    exact (mem_sdiff.mp hv).2 hq
  have hC' := hC X hX
  have hsub : support H X ⊆ A ∪ B := by
    intro v hv
    by_cases hu : v ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,(mem_filter.mp hv).1⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hu⟩)
  have hcount := card_le_card hsub
  have hcount' := card_union_le A B
  have hBX : (B.card:ℤ) ≤ edgesBetween H B X := by
    unfold edgesBetween
    calc
      (B.card:ℤ) = ∑ v ∈ B, (1:ℤ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        obtain ⟨x,hx,e⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
        rw [neighboursIn_card]
        have h := card_pos.mpr (show (X.filter (H.Adj v)).Nonempty from ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
        omega
  have hBK : B ⊆ K := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩
  have hKW : K ⊆ W := fun v hv => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩
  have hAU : A ⊆ U := inter_subset_left
  have hXU : X ⊆ U := sdiff_subset
  have hAX : Disjoint A X := by
    apply disjoint_left.mpr
    intro v hv hx
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hv).2
  have hAXU : A ∪ X = U := by ext v; simp [A,X]; tauto
  have hsplit : edgesBetween H K A + edgesBetween H K X = edgesBetween H K U := by
    unfold edgesBetween
    rw [← sum_add_distrib,← hAXU]
    apply sum_congr rfl
    intro v _
    exact (neighboursIn_disjoint_union H hAX v).symm
  have h1 := edges_mono H hBK (subset_refl X)
  have h2 := edges_mono H hKW (subset_refl U)
  have h3 := edgesBetween_comm H W U
  have hcut := cut_split H U
  change cutPayment H 5 U = (A.card:ℤ) - (∑ v ∈ X, (5-(H.degree v:ℤ))) + edgesBetween H U W at hcut
  change edgesBetween H K A ≤ cutPayment H 5 U
  omega

theorem cut_nonneg (hC : Capacity H) (U : Finset V) :
    0 ≤ cutPayment H 5 U := by
  have h := cut_full_boundary H hC U
  have hn : 0 ≤ edgesBetween H (Q H \ U) (U ∩ Q H) :=
    sum_nonneg (fun v _ => nin_nonneg H _ v)
  omega

theorem induced_le (hC : Capacity H) (U : Finset V) :
    inducedExcess H 5 U ≤ inducedExcess H 5 univ := by
  have he : univ \ (univ \ U) = U := by ext v; simp
  have h := inducedExcess_sdiff H 5 (univ \ U)
  rw [he] at h
  have hn := cut_nonneg H hC (univ \ U)
  omega

/-- If no full vertex is deleted, strict support degree makes
every nonempty deletion strictly decrease the excess. -/
theorem strict_cut (U : Finset V) (hU : Disjoint U (Q H))
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hne : U.Nonempty) : 0 < cutPayment H 5 U := by
  classical
  have hA : U ∩ Q H = ∅ := disjoint_iff_inter_eq_empty.mp hU
  have hX : U \ Q H = U := by
    apply Subset.antisymm sdiff_subset
    intro v hv
    exact mem_sdiff.mpr ⟨hv,fun hq => disjoint_left.mp hU hv hq⟩
  have hQ : Q H ⊆ univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _,fun hu => disjoint_left.mp hU hu hv⟩
  have h := cut_split H U
  rw [hA,hX,card_empty,Nat.cast_zero,zero_sub] at h
  have hsum : (∑ v ∈ U, (5-(H.degree v:ℤ))) < edgesBetween H U (Q H) := by
    unfold edgesBetween
    exact sum_lt_sum_of_nonempty hne (fun v hv => hstrict v (fun hq => disjoint_left.mp hU hv hq))
  have hb := edges_mono H (subset_refl U) hQ
  omega

theorem no_full_crossing (hC : Capacity H) {U : Finset V}
    (hzero : cutPayment H 5 U = 0) {v w : V}
    (hv : v ∈ Q H) (hvu : v ∉ U) (hw : w ∈ Q H) (hwu : w ∈ U) :
    ¬ H.Adj v w := by
  classical
  intro e
  let A := U ∩ Q H
  let B := Q H \ U
  have hvB : v ∈ B := mem_sdiff.mpr ⟨hv,hvu⟩
  have hwA : w ∈ A := mem_inter.mpr ⟨hwu,hw⟩
  have hn : 1 ≤ neighboursIn H A v := by
    rw [neighboursIn_card]
    have h := card_pos.mpr (show (A.filter (H.Adj v)).Nonempty from ⟨w,mem_filter.mpr ⟨hwA,e⟩⟩)
    omega
  have hb : neighboursIn H A v ≤ edgesBetween H B A :=
    single_le_sum (fun u _ => nin_nonneg H A u) hvB
  have h := cut_full_boundary H hC U
  change edgesBetween H B A ≤ cutPayment H 5 U at h
  omega

/-- A connected full core cannot be split across a zero-payment
cut, provided at least one full vertex survives. -/
theorem full_core_survives (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    {U : Finset V} (hzero : cutPayment H 5 U = 0)
    (hkeep : ∃ v ∈ Q H, v ∉ U) : Disjoint U (Q H) := by
  classical
  obtain ⟨v,hv,hvu⟩ := hkeep
  apply disjoint_left.mpr
  intro w hwu hw
  let K := H.induce (↑(Q H) : Set V)
  let a : ↥(↑(Q H) : Set V) := ⟨v,hv⟩
  let b : ↥(↑(Q H) : Set V) := ⟨w,hw⟩
  have reach : K.Reachable a b := hconn.preconnected a b
  have closed {z : ↥(↑(Q H) : Set V)} (h : Relation.ReflTransGen K.Adj a z) :
      (z:V) ∉ U := by
    induction h with
    | refl => exact hvu
    | tail _ e ih =>
      intro hzu
      exact no_full_crossing H hC hzero (by exact Subtype.property _) ih (by exact Subtype.property _) hzu e
  exact closed ((K.reachable_iff_reflTransGen a b).1 reach) hwu

theorem kernel_full_survives (hcap : ∀ v, H.degree v ≤ 6)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6) :
    ∃ v ∈ Q H, v ∈ supportVertices F := by
  obtain ⟨v,hv,w,e⟩ := hF.has_nonisolated_full_vertex
    (fun v => (SimpleGraph.degree_le_of_le hFH).trans (hcap v))
  have hl : F.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hFH
  have hu := hcap v
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_supportVertices.mpr e.left_mem_support⟩

/-- Use the actual decidable adjacency instances at both graphs. -/
theorem induced_mono {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (U : Finset V) :
    inducedExcess F 5 U ≤ inducedExcess H 5 U := by
  unfold inducedExcess
  apply sum_le_sum
  intro v _
  apply sub_le_sub_right
  rw [neighboursIn_card,neighboursIn_card]
  exact_mod_cast card_le_card (show U.filter (F.Adj v) ⊆ U.filter (H.Adj v) from
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hFH (mem_filter.mp hw).2⟩)

theorem induced_strict {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F < H) : inducedExcess F 5 univ < inducedExcess H 5 univ := by
  classical
  have hback : ¬ H ≤ F := not_le_of_gt hFH
  obtain ⟨v,w,he,hn⟩ : ∃ v w, H.Adj v w ∧ ¬ F.Adj v w := by
    change ¬ (∀ ⦃v w : V⦄, H.Adj v w → F.Adj v w) at hback
    push Not at hback
    exact hback
  unfold inducedExcess
  simp only [neighboursIn_univ]
  apply sum_lt_sum
  · intro a _
    have h : F.degree a ≤ H.degree a := SimpleGraph.degree_le_of_le hFH.le
    omega
  · refine ⟨v,mem_univ _,?_⟩
    have hsub : F.neighborFinset v ⊂ H.neighborFinset v := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun a ha => (H.mem_neighborFinset v a).2 (hFH.le ((F.mem_neighborFinset v a).1 ha)),?_⟩
      intro h
      exact hn ((F.mem_neighborFinset v w).1 (h.symm ▸ (H.mem_neighborFinset v w).2 he))
    have hh := card_lt_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at hh
    omega

theorem kernel_six_count {H F : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel F.Adj]
    [Fintype F.support] [DecidableRel (F.induce F.support).Adj]
    (hFH : F ≤ H) (hcap : ∀ v, H.degree v ≤ 6) :
    (univ.filter (fun v : F.support => (F.induce F.support).degree v = 6)).card ≤
      (Q H).card := by
  classical
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro v hv
  have h := (mem_filter.mp hv).2
  rw [induce_support_degree_eq] at h
  have hl := SimpleGraph.degree_le_of_le hFH (v := (v : V))
  have hh := hcap v
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- Host range alone suffices to apply the bounded external density
interface to any edge-minimal six-colour obstruction. -/
theorem actual_kernel_density (density : BoundedDensity.{u})
    {H F : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel F.Adj]
    (hn : Fintype.card V ≤ 18) (hq : (Q H).card ≤ 10)
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6)
    (hcap : ∀ v, H.degree v ≤ 6) :
    3 ≤ inducedExcess F 5 (supportVertices F) := by
  classical
  letI : Fintype F.support := Fintype.ofFinite _
  letI : DecidableRel (F.induce F.support).Adj := Classical.decRel _
  have hs := (Fintype.card_le_of_injective (Subtype.val : F.support → V) Subtype.val_injective).trans hn
  have h6 := (kernel_six_count hFH hcap).trans hq
  have hk := hF.sixCritical_induce_support
    (fun v => (SimpleGraph.degree_le_of_le hFH).trans (hcap v))
  have hd := density F.support hs (F.induce F.support) hk h6
  rw [inducedExcess_support_eq_induce_univ, inducedExcess_univ_eq_twice_edges_sub]
  exact hd

/-- Bounded density suffices for the strict half of the R92
support-capacity argument. No global LMZ theorem is assumed. -/
theorem bounded_host_colourable (density : BoundedDensity.{u})
    (hn : Fintype.card V ≤ 18) (hq : (Q H).card ≤ 10)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hex : inducedExcess H 5 univ < 3) : HasKColouring H 6 := by
  classical
  by_contra hncol
  obtain ⟨F,hFH,hF⟩ := exists_edgeMinimalObstruction hncol
  letI : DecidableRel F.Adj := Classical.decRel _
  have hd := actual_kernel_density density hn hq hFH hF hcap
  have hm := induced_mono H hFH (supportVertices F)
  have hu := induced_le H hC (supportVertices F)
  omega

/-- Equality half of the support-capacity argument with the exact
bounded density input, restricted to actual kernels of this host. -/
theorem bounded_kernel_eq_host (density : BoundedDensity.{u})
    (hn : Fintype.card V ≤ 18) (hq : (Q H).card ≤ 10)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hex : inducedExcess H 5 univ ≤ 3)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ H) (hF : EdgeMinimalObstruction F 6) : F = H := by
  classical
  let U := supportVertices F
  let W := univ \ U
  have hW : univ \ W = U := by ext v; simp [W]
  have hd : 3 ≤ inducedExcess F 5 U :=
    actual_kernel_density density hn hq hFH hF hcap
  have hm := induced_mono H hFH U
  have hcut := inducedExcess_sdiff H 5 W
  rw [hW] at hcut
  have hnon := cut_nonneg H hC W
  have hz : cutPayment H 5 W = 0 := by omega
  obtain ⟨v,hv,hu⟩ := kernel_full_survives H hcap hFH hF
  have hkeep : ∃ v ∈ Q H, v ∉ W :=
    ⟨v,hv,fun hw => (mem_sdiff.mp hw).2 hu⟩
  have hdis := full_core_survives H hC hconn hz hkeep
  have hWe : W = ∅ := by
    by_contra hne
    have hp := strict_cut H W hdis hstrict (nonempty_iff_ne_empty.mpr hne)
    omega
  have hU : U = univ := by rw [← hW,hWe]; simp
  rw [hU] at hd
  by_contra hne
  have hlt := induced_strict H (lt_of_le_of_ne hFH hne)
  omega

theorem bounded_host_colourable_or_critical (density : BoundedDensity.{u})
    (hn : Fintype.card V ≤ 18) (hq : (Q H).card ≤ 10)
    (hcap : ∀ v, H.degree v ≤ 6) (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hex : inducedExcess H 5 univ ≤ 3) :
    HasKColouring H 6 ∨ EdgeMinimalObstruction H 6 := by
  classical
  by_cases h : HasKColouring H 6
  · exact .inl h
  · obtain ⟨F,hFH,hF⟩ := exists_edgeMinimalObstruction h
    letI : DecidableRel F.Adj := Classical.decRel _
    exact .inr (bounded_kernel_eq_host H density hn hq hcap hC
      hconn hstrict hex hFH hF ▸ hF)


end Main7A2.Lean2R143.KernelLight
#print axioms Main7A2.Lean2R143.KernelLight.bounded_host_colourable
#print axioms Main7A2.Lean2R143.KernelLight.bounded_kernel_eq_host
#print axioms Main7A2.Lean2R143.KernelLight.bounded_host_colourable_or_critical
