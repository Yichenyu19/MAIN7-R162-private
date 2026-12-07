import Main7A2.CollabOneTwoFourCode
import Main7A2.SixPaymentGate
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Internal edge count, with the induced graph on the actual finite set. -/
def internalEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Nat :=
  (G.induce (↑S : Set V)).edgeFinset.card

theorem internal_twice (S : Finset V) :
    edgesBetween G S S=2*(internalEdges G S:ℤ) := by
  exact Main7A2.sum_neighboursIn_eq_two_induced_edges G S

theorem internal_bound (S : Finset V) (k : Nat) (hk : S.card=k) :
    2*(internalEdges G S:ℤ) ≤ (k:ℤ)*((k:ℤ)-1) := by
  classical
  have hp (v : V) (hv : v∈S) :
      neighboursIn G S v≤(k:ℤ)-1 := by
    have hs : S.filter (G.Adj v) ⊆ S.erase v :=
      fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv,hk] at h
    have hpos := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
    rw [hk] at hpos
    rw [r35c_neighboursIn_card]
    omega
  have h := sum_le_sum (s:=S) hp
  simp only [sum_const,nsmul_eq_mul,hk] at h
  change edgesBetween G S S≤(k:ℤ)*((k:ℤ)-1) at h
  rw [internal_twice] at h
  exact h

theorem one_two_four_internal_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=4) :
    let r := internalEdges G (activeSix G)
    let w := internalEdges G (degreeClass G 5)
    let c := internalEdges G (CleanSix G)
    (r=2 ∧ w=6 ∧ c=0) ∨ (r=3 ∧ w=5 ∧ c=0) ∨ (r=3 ∧ w=6 ∧ c=1) := by
  classical
  dsimp only
  let R := activeSix G
  let C := CleanSix G
  let W := degreeClass G 5
  obtain ⟨_,hC,hR⟩ := one_two_populations hc h2 hQ hbad
  have hRC : Disjoint R C := disjoint_left.mpr (fun _ hr hc' =>
    (mem_sdiff.mp hr).2 (mem_union_right _ hc'))
  have hRW : Disjoint (R∪C) W := core_five_disjoint
  have hzero : edgesBetween G R W=0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro q hq
    rw [r35c_neighboursIn_card]
    have he : W.filter (G.Adj q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact one_two_five_avoids_active hc h2 hQ hbad
        ((mem_degreeClass G v 5).1 (mem_filter.mp hv).1) hq (mem_filter.mp hv).2.symm
    simp [he]
  have hsum (S : Finset V) (k : ℤ)
      (hr : ∀ v∈S, neighboursIn G (OneTwoResidual G) v=k) :
      edgesBetween G S R+edgesBetween G S C+edgesBetween G S W=(S.card:ℤ)*k := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ v∈S,k := by
        apply sum_congr rfl
        intro v hv
        have h := hr v hv
        unfold OneTwoResidual at h
        rw [neighboursIn_disjoint_union G hRW,neighboursIn_disjoint_union G hRC] at h
        exact h
      _ = _ := by simp [nsmul_eq_mul]
  have hr := hsum R 4 (fun q hq => one_two_active_residual_degree hc h2 hQ hbad hq)
  have hw := hsum W 5 (fun q hq => one_two_five_residual_degree hc h2 hQ hbad hq)
  have hclean := hsum C 4 (fun q hq => one_two_clean_residual_degree hc h2 hQ hbad hq)
  change R.card=3 at hR
  change C.card=4 at hC
  change W.card=4 at h5
  rw [hR,hzero,internal_twice] at hr
  rw [h5,edgesBetween_comm G W R,hzero,internal_twice] at hw
  rw [hC,edgesBetween_comm G C R,edgesBetween_comm G C W,internal_twice] at hclean
  have hrb := internal_bound (G:=G) R 3 hR
  have hwb := internal_bound (G:=G) W 4 h5
  norm_num at hr hw hclean hrb hwb
  apply four_case_edge_counts (internalEdges G R) (internalEdges G W) (internalEdges G C)
  · omega
  · omega
  · omega

end Main7A2.Collab
#print axioms Main7A2.Collab.internal_bound
#print axioms Main7A2.Collab.one_two_four_internal_profile
