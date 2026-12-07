import Main7A2.AuditR81R66AppendixQClosed
import Main7A2.R51CRoutedKernel
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

def Q : Finset V := univ.filter (fun v => H.degree v = 6)
def support (X : Finset V) : Finset V := (Q H).filter (fun q => ∃ x ∈ X, H.Adj q x)
def Capacity : Prop :=
  ∀ X : Finset V, Disjoint X (Q H) →
    (∑ v ∈ X, (5-(H.degree v:ℤ))) ≤ ((support H X).card:ℤ)

theorem nin_nonneg (A : Finset V) (v : V) : 0 ≤ neighboursIn H A v := by
  rw [r35c_neighboursIn_card]
  positivity

theorem nin_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    neighboursIn H A v ≤ neighboursIn H B v := by
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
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
        rw [r35c_neighboursIn_card]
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

/-- A critical edge set on the retained vertices has no greater
excess than the original host. No six-critical density assumption
is used in this theorem. -/
theorem subgraph_excess_le (hC : Capacity H) (U : Finset V)
    (E : Finset (Sym2 (↥(↑U : Set V))))
    (hE : E ⊆ (H.induce (↑U : Set V)).edgeFinset) :
    2*(E.card:ℤ)-5*(U.card:ℤ) ≤ 2*edgeCount H-5*vertexCount (V := V) := by
  have h := induced_le H hC U
  rw [inducedExcess_eq_twice_edges_sub,RoutedCharge.r51c_univ_excess] at h
  have hcard := card_le_card hE
  omega

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.cut_split
#print axioms Main7A2.SixSupport.cut_full_boundary
#print axioms Main7A2.SixSupport.cut_nonneg
#print axioms Main7A2.SixSupport.induced_le
#print axioms Main7A2.SixSupport.strict_cut
#print axioms Main7A2.SixSupport.subgraph_excess_le
