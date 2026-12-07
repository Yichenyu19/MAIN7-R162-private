import Main7A2.Lean0R158SingletonZeroQuartic
import Main7A2.AuditR76R66RigidCancellation

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual receiver saturation when the clean set is empty and the
two private receiver types have total size at most two. -/
theorem two_private_receiver_structure (hc : SevenCritical G) (hS : defectSum G≤2)
    (hz : (ActualClean G).card=0)
    (hp : (ActualFiveReceivers G).card=1)
    (hn : (PrivateQuarticSupports G).card=1) :
    (degreeClass G 3).card≤2 ∧
    (∀ y∈privateCubicSupports G, ∀ w∈R66Receivers G, G.Adj y w) ∧
    (∀ y∈privateCubicSupports G, ∀ s∈RigidSix G, ¬ G.Adj y s) ∧
    ((degreeClass G 3).card=2 → ∀ w∈R66Receivers G,
      neighboursIn G (privateCubicSupports G) w=6) := by
  classical
  let L := privateCubicSupports G
  let R := R66Receivers G
  have hZ : ActualClean G=∅ := card_eq_zero.mp hz
  have hR : R.card=2 := by
    have hd := r76_quartic_receiver_disjoint (G:=G)
    rw [hZ,empty_union] at hd
    change (ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G).card=2
    rw [hZ,empty_union,card_union_of_disjoint hd,hp,hn]
  have hL7 (v : V) (hv : v∈L) : G.degree v=7 := (r76_private_cubic_owner hv).1
  have hcap (w : V) (hw : w∈R) : neighboursIn G L w≤6 := by
    change w∈ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G at hw
    rw [hZ,empty_union] at hw
    rcases mem_union.mp hw with hw|hw
    · exact private_five_full_slots hL7 hw
    · obtain ⟨_,dw,a,da,he⟩ := mem_filter.mp hw
      have ha : a∈lowHits G w := by rw [he]; simp
      have e := ((mem_lowHits G w a).1 ha).1
      have hsub : L.filter (G.Adj w) ⊆ (G.neighborFinset w).erase a := by
        intro v hv
        obtain ⟨hvL,ev⟩ := mem_filter.mp hv
        refine mem_erase.mpr ⟨?_,(G.mem_neighborFinset w v).2 ev⟩
        intro h
        have hd := hL7 v hvL
        rw [h,da] at hd
        omega
      have h := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset w a).2 e),SimpleGraph.card_neighborFinset_eq_degree,dw] at h
      rw [r35c_neighboursIn_card]
      omega
  have hrow (y : V) (hy : y∈L) : R.filter (G.Adj y)=R := by
    have hl := r76_private_cubic_two_receivers hc hS hy
    rw [r35c_neighboursIn_card] at hl
    change 2≤((R.filter (G.Adj y)).card:ℤ) at hl
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hadj (y : V) (hy : y∈L) (w : V) (hw : w∈R) : G.Adj y w := by
    have h := hw
    rw [← hrow y hy] at h
    exact (mem_filter.mp h).2
  have hrigid (y : V) (hy : y∈L) (s : V) (hs : s∈RigidSix G) : ¬G.Adj y s := by
    intro e
    have hh : y∈RigidCubicSupports G := mem_filter.mpr ⟨hy,s,hs,e⟩
    have h := r76_rigid_cubic_three_receivers hc hS (by omega : (ActualClean G).card≤1) hh
    rw [r35c_neighboursIn_card,hrow y hy,hR] at h
    omega
  have hLC := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero] at hLC
  change L.card=3*(degreeClass G 3).card at hLC
  have hfull (w : V) (hw : w∈R) : neighboursIn G L w=(L.card:ℤ) := by
    have he : L.filter (G.Adj w)=L := by
      ext v
      simp only [mem_filter]
      exact ⟨And.left,fun hv => ⟨hv,(hadj v hv w hw).symm⟩⟩
    rw [r35c_neighboursIn_card,he]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<R.card by omega)
  have h1 := hcap w hw
  rw [hfull w hw] at h1
  refine ⟨by omega,hadj,hrigid,?_⟩
  intro hg w hw
  rw [hfull w hw,hLC,hg]
  norm_num

end Main7A2.Lean0R159
#print axioms Main7A2.Lean0R159.two_private_receiver_structure
