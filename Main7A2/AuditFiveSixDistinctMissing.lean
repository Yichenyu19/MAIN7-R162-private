import Main7A2.AuditFiveSixRetainedSix
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A nonroot six-vertex presenting the discarded colour cannot
remain full in any actual single-deletion kernel. -/
theorem single_kernel_six_not_full
    {x y s : V} (e : G.Adj x y) (hs : G.degree s = 6)
    (hsx : s ≠ x) (hsy : s ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hp : ¬ φ.Missing s c)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c)) :
    F.degree s ≠ 6 := by
  classical
  intro h6
  let H := φ.rootedRetention (univ.erase c)
  have hHG := common_retained_le e φ (univ.erase c)
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  have hle' : H.degree s ≤ G.degree s := SimpleGraph.degree_le_of_le hHG
  have heq : H.degree s = G.degree s := by omega
  obtain ⟨u,ed,hcol⟩ := φ.exists_colour_of_not_missing hp
  have hret := AuditTight.star_of_degree_eq hHG heq (fanRoot_adj_iff.mp ed).1
  rcases hret with ⟨ed',hm⟩ | hr
  · exact (mem_erase.mp hm).1 hcol
  · rw [SimpleGraph.edge_adj] at hr
    rcases hr.1 with h | h
    · exact hsx h.1
    · exact hsy h.1

/-- Two retained six-stems cannot have the same missing common
colour. The proof counts actual remaining root neighbours in one
single-deletion kernel, not abstract colour slots. -/
theorem five_six_two_retained_six_distinct_missing (hc : SevenCritical G)
    {x y s t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (ht : G.degree t = 6)
    (hsx : s ≠ x) (htx : t ≠ x) (hst : s ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y s) (g : (FanRoot G x y).Adj y t)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (γ : Fin 7) (hγs : φ.Missing s γ) (hγt : φ.Missing t γ) : False := by
  classical
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ f hf hγs
  have hR := commonPresent_card hc e φ
  obtain ⟨c,hcR,hcnot⟩ := exists_mem_notMem_of_card_lt_card
    (show ({γ} : Finset (Fin 7)).card < (commonPresent φ).card by simp; omega)
  have hcγ : c ≠ γ := fun h => hcnot (by simp [h])
  have hcy := (mem_filter.mp hcR).2.2
  obtain ⟨w,j,hj⟩ := φ.exists_colour_of_not_missing hcy
  have hwx : w ≠ x := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp j).2 (by simp [Sym2.eq_swap])
  have hws : w ≠ s := by
    intro h
    subst w
    exact hf (hj.symm ▸ hcR)
  have hwt : w ≠ t := by
    intro h
    subst w
    exact hg (hj.symm ▸ hcR)
  have hp (v : V) (hv : G.degree v = 6) (hvx : v ≠ x) (hvy : v ≠ y)
      (hm : φ.Missing v γ) : ¬ φ.Missing v c := by
    intro hn
    obtain ⟨a,ha⟩ := six_missing_singleton e hv hvx hvy φ
    have h1 : γ ∈ φ.retainedMissing univ v := by simp [retainedMissing,hm]
    have h2 : c ∈ φ.retainedMissing univ v := by simp [retainedMissing,hn]
    rw [ha,mem_singleton] at h1 h2
    exact hcγ (h2.trans h1.symm)
  have hsP := hp s hs hsx f.ne.symm hγs
  have htP := hp t ht htx g.ne.symm hγt
  obtain ⟨F,hFH,hF,hroot,hxlo,hxhi,hylo,hyhi,hsum,hcap,hcount⟩ :=
    five_six_single_kernel_capacity hc e hx hy φ c hcR
  have hsF := single_kernel_six_not_full e hs hsx f.ne.symm φ c hsP hFH
  have htF := single_kernel_six_not_full e ht htx g.ne.symm φ c htP hFH
  have hwF : ¬ F.Adj y w := by
    intro ed
    rcases hFH ed with ⟨ed',hm⟩ | hr
    · exact (mem_erase.mp hm).1 hj
    · rw [SimpleGraph.edge_adj] at hr
      rcases hr.1 with h | h
      · exact e.ne h.1.symm
      · exact hwx h.2
  let N := ((((G.neighborFinset y).erase x).erase s).erase t).erase w
  have hxN := (G.mem_neighborFinset y x).2 e.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 (fanRoot_adj_iff.mp f).1⟩
  have htN : t ∈ ((G.neighborFinset y).erase x).erase s :=
    mem_erase.mpr ⟨hst.symm,mem_erase.mpr ⟨htx,(G.mem_neighborFinset y t).2 (fanRoot_adj_iff.mp g).1⟩⟩
  have hwN : w ∈ (((G.neighborFinset y).erase x).erase s).erase t :=
    mem_erase.mpr ⟨hwt,mem_erase.mpr ⟨hws,mem_erase.mpr ⟨hwx,
      (G.mem_neighborFinset y w).2 (fanRoot_adj_iff.mp j).1⟩⟩⟩
  have hN : N.card = 1 := by
    dsimp [N]
    rw [card_erase_of_mem hwN,card_erase_of_mem htN,card_erase_of_mem hsN,
      card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
  let D := (F.neighborFinset y).filter (fun v => F.degree v = 6 ∧ v ≠ x)
  have hsub : D ⊆ N := by
    intro v hv
    obtain ⟨hvN,hv6,hvx⟩ := mem_filter.mp hv
    have ev := (F.mem_neighborFinset y v).1 hvN
    have hvs : v ≠ s := fun h => hsF (h ▸ hv6)
    have hvt : v ≠ t := fun h => htF (h ▸ hv6)
    have hvw : v ≠ w := fun h => hwF (h ▸ ev)
    have eG := (hFH.trans (common_retained_le e φ (univ.erase c))) ev
    exact mem_erase.mpr ⟨hvw,mem_erase.mpr ⟨hvt,mem_erase.mpr ⟨hvs,
      mem_erase.mpr ⟨hvx,(G.mem_neighborFinset y v).2 eG⟩⟩⟩⟩
  have h := card_le_card hsub
  change 2 ≤ D.card at hcount
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.single_kernel_six_not_full
#print axioms Main7A2.AuditSpecial.five_six_two_retained_six_distinct_missing
