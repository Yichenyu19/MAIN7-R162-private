import Main7A2.AuditR80R66JointClosed
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The exact OneSlot entrance from a genuine root table.
The two original missing colours and the retained sy colour
are three distinct missing colours in the double-star core. -/
theorem r80_oneSlot_from_root (hc : SevenCritical G)
    {s x y : W} (ex : G.Adj s x) (ey : G.Adj s y)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G s x) 7)
    (f : (FanRoot G s x).Adj s y) (hf : φ.colour f ∈ commonPresent φ) :
    ∃ (T : DoubleStarTable G x y s) (z : Fin 7), T.OneSlot z := by
  classical
  obtain ⟨T,hr,hrU,hMiss⟩ := r78_doubleStar_table_from_root ex ey hind hxy hc φ f hf
  have hU := T.U_card ex.symm
  have hV := T.Vpal_card
  rw [hx] at hU
  rw [hy] at hV
  have hU4 : T.U.card = 4 := by omega
  let A := φ.retainedMissing univ s
  let L := insert (T.b s) A
  have hA : A.card = 2 := by
    have h := φ.degree_add_fanMissing ex s
    simp only [hs,true_or,ite_true] at h
    dsimp [A]
    omega
  have hnr : T.b s ∉ A := by
    intro h
    exact (mem_filter.mp h).2 f hr.symm
  have hL : L.card = 3 := by
    dsimp [L]
    rw [card_insert_of_notMem hnr,hA]
  have hsub : L ⊆ T.U := by
    intro c hc'
    rcases mem_insert.mp hc' with rfl | hm
    · exact hrU
    · exact (hMiss c (mem_filter.mp hm).2).1
  obtain ⟨z,hzU,hzL⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < T.U.card by omega)
  have he : T.U.erase z = L := by
    symm
    apply eq_of_subset_of_card_le
    · intro c hc'
      exact mem_erase.mpr ⟨fun he => hzL (he ▸ hc'),hsub hc'⟩
    · rw [card_erase_of_mem hzU,hU4,hL]
  refine ⟨T,z,⟨hU4,hV,hzU,hrU,fun he => hzL (by simp [L,he]),?_⟩⟩
  intro c hc' hcz
  have hmem : c ∈ L := he ▸ mem_erase.mpr ⟨hcz,hc'⟩
  rcases mem_insert.mp hmem with rfl | hm
  · exact T.b_missing s ey.symm
  · exact (hMiss c (mem_filter.mp hm).2).2

namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- Each nonfull nonroot x-neighbour is counted in the actual
double-star table, without assuming anything about its colours. -/
theorem nonfull_counted {p : W} (ep : G.Adj x p) (hps : p ≠ s)
    (hpf : G.degree p < 7) : T.Counted p := by
  classical
  by_cases hpy : G.Adj y p
  · exact .inl hpy
  let H := doubleStarCore G x y
  have hsub : H.neighborFinset p ⊆ (G.neighborFinset p).erase x := by
    intro v hv
    have e := (H.mem_neighborFinset p v).1 hv
    exact mem_erase.mpr ⟨e.1.2.2,(G.mem_neighborFinset p v).2 e.1.1⟩
  have hd := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset p x).2 ep.symm),
    SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at hd
  have hD := T.col.degree_retained_add_missing univ p
  have he : (T.col.retainedGraph univ).degree p = H.degree p := by
    unfold SimpleGraph.degree
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset,T.col.retainedGraph_univ,H]
  rw [he,card_univ,Fintype.card_fin] at hD
  obtain ⟨c,hc',hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.a p}:Finset (Fin 7)).card < (T.col.retainedMissing univ p).card by simp; omega)
  exact .inr ⟨hpy,c,fun he => hn (by simp [he]),(mem_filter.mp hc').2⟩

end DoubleStarTable

/-- Independent five-owners sharing a six-root, with another
six-neighbour at x, cannot have two counted nonroot neighbours. -/
theorem r80_shared_six_two_rows_impossible (hc : SevenCritical G)
    {s x y t p q : W} (ex : G.Adj s x) (ey : G.Adj s y)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (ht : G.degree t = 6) (hts : t ≠ s) (ext : G.Adj x t)
    (ep : G.Adj x p) (hps : p ≠ s) (eq : G.Adj x q) (hqs : q ≠ s)
    (hpq : p ≠ q) (hp : G.Adj y p ∨ G.degree p < 7)
    (hq : G.Adj y q ∨ G.degree q < 7) : False := by
  classical
  have f : (FanRoot G s x).Adj s y :=
    (fanRoot_adj_of_ne ey.symm ey.ne.symm hxy.symm).symm
  obtain ⟨φ,hφ⟩ := r78_shared_six_common_table hc ex hs hx hy hxy.symm f ht hts ext
  obtain ⟨T,z,hT⟩ := r80_oneSlot_from_root hc ex ey hs hx hy hxy hind φ f hφ
  have hpT : T.Counted p := hp.elim Or.inl (T.nonfull_counted ep hps)
  have hqT : T.Counted q := hq.elim Or.inl (T.nonfull_counted eq hqs)
  exact T.joint_restoration hc ex.symm ey.symm hind hT ep hps eq hqs hpq hpT hqT

/-- Triple-six exclusivity, with no ordinary/excess assumptions:
two other six-neighbours are already two counted rows. -/
theorem r80_triple_six_exclusive (hc : SevenCritical G)
    {x y s : W} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (hs : G.degree s = 6) (ex : G.Adj x s) (ey : G.Adj y s)
    (hthree : 3 ≤ ((degreeClass G 6).filter (G.Adj x)).card) : False := by
  classical
  let F := (degreeClass G 6).filter (G.Adj x)
  have hsF : s ∈ F := mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs,ex⟩
  have hF : 2 ≤ (F.erase s).card := by
    rw [card_erase_of_mem hsF]
    change 3 ≤ F.card at hthree
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (F.erase s).card by omega)
  obtain ⟨q,hq,hqp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p}:Finset W).card < (F.erase s).card by simp; omega)
  have hqp' : q ≠ p := fun he => hqp (by simp [he])
  obtain ⟨hps,hpF⟩ := mem_erase.mp hp
  obtain ⟨hqs,hqF⟩ := mem_erase.mp hq
  obtain ⟨hp6,ep⟩ := mem_filter.mp hpF
  obtain ⟨hq6,eq⟩ := mem_filter.mp hqF
  have hpd := (mem_degreeClass G p 6).1 hp6
  have hqd := (mem_degreeClass G q 6).1 hq6
  exact r80_shared_six_two_rows_impossible hc ex.symm ey.symm hs hx hy hxy hind
    hpd hps ep ep hps eq hqs hqp'.symm (.inr (by omega)) (.inr (by omega))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r80_oneSlot_from_root
#print axioms Main7A2.AuditSpecial.DoubleStarTable.nonfull_counted
#print axioms Main7A2.AuditSpecial.r80_shared_six_two_rows_impossible
#print axioms Main7A2.AuditSpecial.r80_triple_six_exclusive
