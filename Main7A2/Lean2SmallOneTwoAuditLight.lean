import Main7A2.Lean2EqualityReceiptBoundsLight
import Main7A2.Lean1SmallOneOneReduction

/-! Independent analytic audit of the remaining (1,2) profile.
If the quartics are not adjacent, their receipts are at least 12.
If they are adjacent, the *full* remote-degree conclusion excludes
five-neighbours at both quartic rows, forcing a parity contradiction. -/
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
open Main7A2.Lean1R1Physical (owners receipt clean)
open Main7A2.Lean1SmallEight (count cut cut_symm count_disjoint count_univ)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem row_mem {a q : V} :
    q∈fullRow G a ↔ G.Adj a q ∧ G.degree q=6 := by simp [fullRow]

private theorem row_sub (a : V) : fullRow G a⊆layer G 6 :=
  fun q hq => (mem_layer G q 6).2 (row_mem.mp hq).2

private theorem layer_dis (i j : Nat) (hne : i≠j) :
    Disjoint (layer G i) (layer G j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact hne (((mem_layer G v i).1 hi).symm.trans ((mem_layer G v j).1 hj))

private theorem row_count (v : V) : count G (layer G 6) v=(fullRow G v).card := by
  unfold count
  congr 1
  ext w
  simp [layer,fullRow,SimpleGraph.mem_neighborFinset,and_comm]

private theorem full_val (hc : SixCritical G) {v w : V} (e : G.Adj v w) :
    7≤G.degree w+(fullRow G v).card := by
  have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset v).filter (fun z => G.degree z=6 ∧ z≠w)⊆fullRow G v :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have hle := card_le_card hs
  omega

/-- In a population with at most two quartics, no support has
three mixed low owners: a cubic owner itself enforces cap two. -/
theorem owner_cap_two_of_two_quartics (hc : SixCritical G)
    (h4 : (layer G 4).card≤2) (q : V) : (owners G q).card≤2 := by
  by_cases h : ∃ a∈owners G q, G.degree a=3
  · obtain ⟨a,ha,hd⟩ := h
    exact (owner_capacity hc q).2 a ha hd
  · have hs : owners G q⊆layer G 4 := by
      intro a ha
      rcases (owner_mem.mp ha).2 with hd|hd
      · exact False.elim (h ⟨a,ha,hd⟩)
      · exact (mem_layer G a 4).2 hd
    exact (card_le_card hs).trans h4

/-- A quartic with no quartic neighbour receives at least twelve
in the two-quartic population. A 4--5 root leaves two private
good supports, and the other row sizes are immediate. -/
theorem unpaired_quartic_receipt_twelve (hc : SixCritical G)
    (h4 : (layer G 4).card≤2) {a : V} (ha : G.degree a=4)
    (hn : ∀ b, G.Adj a b → G.degree b≠4) : 12≤receipt G a := by
  classical
  let F := fullRow G a
  have hF : 2≤F.card := full_neighbours_two hc a
  have hu := card_le_card (filter_subset (fun v => G.degree v=6) (G.neighborFinset a))
  rw [G.card_neighborFinset_eq_degree,ha] at hu
  change F.card≤4 at hu
  by_cases h2 : F.card=2
  · exact quartic_two_receipt_bound hc ha h2
  by_cases h3 : F.card=3
  · have hN : (G.neighborFinset a).card=4 := by rw [G.card_neighborFinset_eq_degree,ha]
    obtain ⟨b,hb,hbF⟩ := exists_mem_notMem_of_card_lt_card
      (show F.card<(G.neighborFinset a).card by omega)
    have e := (G.mem_neighborFinset a b).1 hb
    have hb6 : G.degree b≠6 := fun h => hbF (mem_filter.mpr ⟨hb,h⟩)
    have hs := (edge_minimal hc).adj_degree_sum_ge e
    have hb5 : G.degree b=5 := by have := hc.degree_le_six b; have := hn b e; omega
    let S := GoodSixSlots G a b
    have hS : 2≤S.card := by
      have h := r99_nearGoodSix_any G (edge_minimal hc) hc.degree_le_six e.symm
        (by omega : G.degree b≤5) (by omega : G.degree a≤5) (by omega)
      change 2≤(GoodSixSlots G a b).card
      omega
    have hSF : S⊆F := by
      intro q hq
      obtain ⟨hqN,_,hq6,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqN,hq6⟩
    have hpriv (q : V) (hq : q∈S) : (owners G q).card=1 := by
      have e := (row_mem.mp (hSF hq)).1
      apply owner_card_one (Or.inr ha) e
      intro z ez hz
      by_contra hza
      have hzb : z≠b := by intro h; rw [h,hb5] at hz; omega
      have h := (mem_filter.mp hq).2.2.2 z hza hzb ez
      omega
    have hpoint (q : V) (hq : q∈S) : 6≤6/(owners G q).card := by
      rw [hpriv q hq]
    have hsum : 6*S.card≤∑ q∈S,6/(owners G q).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s:=S) hpoint)
    have hle := sum_le_sum_of_subset_of_nonneg hSF (fun q _ _ => Nat.zero_le (6/(owners G q).card))
    change 12≤∑ q∈F,6/(owners G q).card
    omega
  · have hF4 : F.card=4 := by omega
    have hpoint (q : V) (hq : q∈F) : 3≤6/(owners G q).card := by
      have ham : a∈owners G q := owner_mem.mpr ⟨(row_mem.mp hq).1.symm,Or.inr ha⟩
      have hp := card_pos.mpr ⟨a,ham⟩
      have hcap := owner_cap_two_of_two_quartics hc h4 q
      have h : (owners G q).card=1 ∨ (owners G q).card=2 := by omega
      rcases h with h|h <;> simp [h]
    have hsum : 3*F.card≤∑ q∈F,6/(owners G q).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s:=F) hpoint)
    change 12≤∑ q∈F,6/(owners G q).card
    omega

/-- A quartic pair has a stronger property than low-owner privacy:
every other neighbour of a full support is itself full. -/
theorem pair_support_full_remote (hc : SixCritical G)
    {a b q v : V} (ha : G.degree a=4) (hb : G.degree b=4)
    (eab : G.Adj a b) (hq : q∈fullRow G a)
    (eqv : G.Adj q v) (hva : v≠a) (hvb : v≠b) : G.degree v=6 := by
  have hq6 := (row_mem.mp hq).2
  have hbq : b≠q := by intro h; rw [h,hq6] at hb; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge eab.symm
  exact tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable eab.symm
    (by omega : G.degree b+G.degree a=6+2) (by omega : G.degree a<6)
    hbq hvb.symm hva.symm (row_mem.mp hq).1 eqv.symm φ

private theorem paired_row_three (hc : SixCritical G) {a b : V}
    (ha : G.degree a=4) (hb : G.degree b=4) (e : G.Adj a b) :
    fullRow G a=(G.neighborFinset a).erase b := by
  ext q
  constructor
  · intro hq
    exact mem_erase.mpr ⟨by intro h; have hd := (row_mem.mp hq).2; rw [h,hb] at hd; omega,
      (mem_filter.mp hq).1⟩
  · intro hq
    obtain ⟨hne,hN⟩ := mem_erase.mp hq
    have ea := (G.mem_neighborFinset a q).1 hN
    exact row_mem.mpr ⟨ea,Main7A2.AuditTight.tight_other_full (edge_minimal hc)
      hc.degree_le_six e (by omega) ea hne⟩

/-- The paired case forces Q=X disjoint union A, and no five vertices.
Handshaking then contradicts the odd sum of degrees 47. -/
theorem one_two_paired_impossible (hc : SixCritical G)
    (hmin : ∀ v, 3≤G.degree v)
    {x a b : V} (hab : a≠b)
    (h3 : layer G 3={x}) (h4 : layer G 4={a,b})
    (hX : (fullRow G x).card=3) (hQ : (layer G 6).card≤6)
    (eab : G.Adj a b) : False := by
  classical
  have dx : G.degree x=3 := (mem_layer G x 3).1 (by rw [h3]; simp)
  have da : G.degree a=4 := (mem_layer G a 4).1 (by rw [h4]; simp)
  have db : G.degree b=4 := (mem_layer G b 4).1 (by rw [h4]; simp)
  let X := fullRow G x
  change X.card=3 at hX
  let A := fullRow G a
  let Q := layer G 6
  let B := layer G 5
  let D := layer G 3∪layer G 4
  have hAeq := paired_row_three hc da db eab
  have hBeq := paired_row_three hc db da eab.symm
  have hA : A.card=3 := by
    change (fullRow G a).card=3
    rw [hAeq,card_erase_of_mem ((G.mem_neighborFinset a b).2 eab),G.card_neighborFinset_eq_degree,da]
  have hAd : Disjoint A X := by
    apply disjoint_left.mpr
    intro q hq hqx
    have h := four_pair_support_private hc da db eab.symm (row_mem.mp hq).2
      (row_mem.mp hq).1 (row_mem.mp hqx).1.symm (by omega : G.degree x≤4)
    rcases h with h|h
    · rw [h,da] at dx; omega
    · rw [h,db] at dx; omega
  have hAX : A∪X⊆Q := union_subset (row_sub a) (row_sub x)
  have hcard := card_le_card hAX
  rw [card_union_of_disjoint hAd,hA,hX] at hcard
  have hQ6 : Q.card=6 := by change Q.card≤6 at hQ; omega
  have hcover : A∪X=Q := eq_of_subset_of_card_le hAX (by
    rw [card_union_of_disjoint hAd,hA,hX]; exact hQ6.le)
  have hXeq : X=G.neighborFinset x := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,dx]; exact hX.ge)
  have hno (v : V) (hv : G.degree v=5) : ¬G.Adj v x ∧ ¬G.Adj v a ∧ ¬G.Adj v b := by
    constructor
    · intro e
      have hm : v∈X := hXeq ▸ (G.mem_neighborFinset x v).2 e.symm
      have hd := (row_mem.mp hm).2
      omega
    · constructor
      · intro e
        have hne : v≠b := by intro h; rw [h,db] at hv; omega
        have hm : v∈fullRow G a := hAeq.symm ▸ mem_erase.mpr ⟨hne,(G.mem_neighborFinset a v).2 e.symm⟩
        have hd := (row_mem.mp hm).2
        omega
      · intro e
        have hne : v≠a := by intro h; rw [h,da] at hv; omega
        have hm : v∈fullRow G b := hBeq.symm ▸ mem_erase.mpr ⟨hne,(G.mem_neighborFinset b v).2 e.symm⟩
        have hd := (row_mem.mp hm).2
        omega
  have hnoA (q : V) (hq : q∈A) (v : V) (hv : v∈B) : ¬G.Adj q v := by
    intro e
    have dv := (mem_layer G v 5).1 hv
    have hva : v≠a := by intro h; rw [h,da] at dv; omega
    have hvb : v≠b := by intro h; rw [h,db] at dv; omega
    have h := pair_support_full_remote hc da db eab hq e hva hvb
    omega
  have hd34 : Disjoint (layer G 3) (layer G 4) := layer_dis 3 4 (by decide)
  have hdB : Disjoint D B := disjoint_union_left.mpr ⟨layer_dis 3 5 (by decide),layer_dis 4 5 (by decide)⟩
  have hdQ : Disjoint (D∪B) Q := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨layer_dis 3 6 (by decide),layer_dis 4 6 (by decide)⟩,layer_dis 5 6 (by decide)⟩
  have huniv : D∪B∪Q=univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true]
    have h1 := hmin v
    have h2 := hc.degree_le_six v
    have h : G.degree v=3 ∨ G.degree v=4 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
    simpa [D,B,Q,layer,or_assoc] using h
  have hparts (v : V) : count G D v+count G B v+count G Q v=G.degree v := by
    rw [←count_disjoint G D B hdB,←count_disjoint G _ _ hdQ,huniv,count_univ]
  have hqD (q : V) (hq : q∈X) : 1≤count G D q := by
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_union_left _ ((mem_layer G x 3).2 dx),(row_mem.mp hq).1.symm⟩⟩
  have hqB (q : V) (hq : q∈X) : count G B q≤1 := by
    have hp := hparts q
    have hval := full_val hc (row_mem.mp hq).1.symm
    have hd := (row_mem.mp hq).2
    have hD := hqD q hq
    have he : count G Q q=(fullRow G q).card := row_count q
    omega
  have hqA (q : V) (hq : q∈A) : count G B q=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hnoA q hq v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hcut : cut G B Q≤3 := by
    rw [cut_symm]
    unfold cut
    rw [←hcover,sum_union hAd]
    have hz : (∑ q∈A,count G B q)=0 := by
      exact sum_eq_zero hqA
    have hle := sum_le_sum (s:=X) hqB
    rw [hz]
    simpa [hX] using hle
  have hBmin : 2*B.card≤cut G B Q := by
    have hp (v : V) (hv : v∈B) : 2≤count G Q v := by
      rw [show count G Q v=(fullRow G v).card from row_count v]
      exact full_neighbours_two hc v
    unfold cut
    simpa [Nat.mul_comm] using (sum_le_sum (s:=B) hp)
  have hB1 : B.card≤1 := by omega
  have hB0 : B.card=0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
    have dv := (mem_layer G v 5).1 hv
    have hBsingle : B={v} := eq_of_subset_of_card_le
      (fun w hw => by
        exact mem_singleton.mpr (card_le_one.mp hB1 w hw v hv)) (by
        simpa using (show B.Nonempty from ⟨v,hv⟩))
    have hD0 : count G D v=0 := by
      obtain ⟨hx,ha,hb⟩ := hno v dv
      simp [count,D,h3,h4,hx,ha,hb]
    have hBB : count G B v=0 := by simp [count,hBsingle]
    have hfull : count G Q v=5 := by have := hparts v; omega
    have hsub : Q.filter (G.Adj v)⊆X := by
      intro q hq
      obtain ⟨hqQ,e⟩ := mem_filter.mp hq
      have hm : q∈A∪X := hcover ▸ hqQ
      rcases mem_union.mp hm with h|h
      · exact False.elim (hnoA q h v hv e.symm)
      · exact h
    have h := card_le_card hsub
    change count G Q v≤X.card at h
    omega
  have hDsum : (∑ v∈D,G.degree v)=11 := by
    rw [show D=layer G 3∪layer G 4 from rfl,sum_union hd34,h3,h4,sum_singleton,sum_pair hab,dx,da,db] <;> decide
  have hBsum : (∑ v∈B,G.degree v)=0 := by rw [card_eq_zero.mp hB0,sum_empty]
  have hQsum : (∑ v∈Q,G.degree v)=36 := by
    have he : (∑ v∈Q,G.degree v)=∑ _v∈Q,(6:Nat) :=
      sum_congr rfl (fun v hv => (mem_layer G v 6).1 hv)
    rw [he]
    simp [hQ6]
  have hsum : (∑ v : V,G.degree v)=47 := by
    rw [←huniv,sum_union hdQ,sum_union hdB,hDsum,hBsum,hQsum]
  have hpar := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at hpar
  omega

/-- Final (1,2) physical terminal; no additional mathematical input. -/
theorem one_two_critical_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : (layer G 3).card=1)
    (h4 : (layer G 4).card=2)
    (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  classical
  obtain ⟨x,hx⟩ := card_eq_one.mp h3
  obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp h4
  have dx : G.degree x=3 := (mem_layer G x 3).1 (by rw [hx]; simp)
  have da : G.degree a=4 := (mem_layer G a 4).1 (by rw [ha]; simp)
  have db : G.degree b=4 := (mem_layer G b 4).1 (by rw [ha]; simp)
  have hmin (v : V) : 3≤G.degree v := by
    have hm := min_degree_two hc v
    by_contra hn
    have hd : G.degree v=2 := by omega
    have hp := card_pos.mpr ⟨v,(mem_layer G v 2).2 hd⟩
    omega
  have hQ : (layer G 6).card≤6 := by have h := excess_layers hc; omega
  have hX := all_loose_row hc hT x dx
  by_cases e : G.Adj a b
  · exact one_two_paired_impossible hc hmin hab hx ha hX hQ e
  · have no_a (v : V) (ev : G.Adj a v) : G.degree v≠4 := by
      intro d
      have hm := (mem_layer G v 4).2 d
      rw [ha] at hm
      rcases mem_insert.mp hm with h|h
      · exact ev.ne h.symm
      · exact e ((mem_singleton.mp h) ▸ ev)
    have no_b (v : V) (ev : G.Adj b v) : G.degree v≠4 := by
      intro d
      have hm := (mem_layer G v 4).2 d
      rw [ha] at hm
      rcases mem_insert.mp hm with h|h
      · exact e (h ▸ ev).symm
      · exact ev.ne (mem_singleton.mp h).symm
    have hrx := loose_cubic_receipt_bound hc dx hX
    have hra := unpaired_quartic_receipt_twelve hc (by omega) da no_a
    have hrb := unpaired_quartic_receipt_twelve hc (by omega) db no_b
    have hsum := Main7A2.Lean1R1Physical.clean_adjusted_conservation G hmin
    change (∑ v∈layer G 3,receipt G v)+(∑ v∈layer G 4,receipt G v)≤
      6*((layer G 6).card-(clean G).card) at hsum
    rw [hx,ha,sum_singleton,sum_pair hab] at hsum
    omega

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.unpaired_quartic_receipt_twelve
#print axioms Main7A2.Lean2Equality.Physical.pair_support_full_remote
#print axioms Main7A2.Lean2Equality.Physical.one_two_paired_impossible
#print axioms Main7A2.Lean2Equality.Physical.one_two_critical_impossible
