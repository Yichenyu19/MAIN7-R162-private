import Main7A2.Lean2EqualityReceiptBoundsLight

/-! Independent verification of the (2,1) small-low configuration.
Uses the certified equality-branch local lemmas, not a second
enumeration or new coloring hypothesis. -/
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem row_mem {a q : V} :
    q∈fullRow G a ↔ G.Adj a q ∧ G.degree q=6 := by simp [fullRow]

private theorem row_sub (a : V) : fullRow G a⊆layer G 6 :=
  fun q hq => (mem_layer G q 6).2 (row_mem.mp hq).2

private theorem private_two_set (hc : SixCritical G) {a : V}
    (ha : G.degree a=3) (hrow : (fullRow G a).card=3) :
    ∃ P : Finset V, P.card=2 ∧ P⊆fullRow G a ∧
      ∀ q∈P, ∀ z, G.Adj q z → G.degree z≤4 → z=a := by
  obtain ⟨p,q,hpq,ep,eq,dp,dq,hp,hq⟩ := loose_cubic_private_pair hc ha hrow
  refine ⟨{p,q},card_pair hpq,?_,?_⟩
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact row_mem.mpr ⟨ep,dp⟩
    · exact row_mem.mpr ⟨eq,dq⟩
  · intro w hw z ez hz
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hp z hz ez
    · exact hq z hz ez

/-- For two loose cubics, sharing a full support forces at least nine
full vertices. The four full neighbours of their common support
avoid both cubic rows, and the private pair of one cubic is disjoint
from the other cubic's row. -/
theorem two_loose_cubic_disjoint_seven (hc : SixCritical G)
    {x z : V} (hx : G.degree x=3) (hz : G.degree z=3) (hxz : x≠z)
    (hX : (fullRow G x).card=3) (hZ : (fullRow G z).card=3)
    (hQ : (layer G 6).card≤7) :
    Disjoint (fullRow G x) (fullRow G z) := by
  classical
  apply disjoint_left.mpr
  intro y hyX hyZ
  obtain ⟨ex,dy⟩ := row_mem.mp hyX
  have ez := (row_mem.mp hyZ).1
  obtain ⟨P,hP,hPX,hpriv⟩ := private_two_set hc hx hX
  have hPZ : Disjoint P (fullRow G z) := by
    apply disjoint_left.mpr
    intro q hp hq
    exact hxz (hpriv q hp z (row_mem.mp hq).1.symm (by omega)).symm
  let R := fullRow G y
  have hR : 4≤R.card := by
    have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six ex.symm
    have hs : (G.neighborFinset y).filter (fun w => G.degree w=6 ∧ w≠x)⊆R :=
      fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
    have h := card_le_card hs
    omega
  have hRX : Disjoint R (fullRow G x) := by
    apply disjoint_left.mpr
    intro w hw hwX
    exact lean1_shared_no_triangle hc hz dy hx (row_mem.mp hw).2 hxz.symm
      ez ex.symm (row_mem.mp hw).1 (row_mem.mp hwX).1
  have hRZ : Disjoint R (fullRow G z) := by
    apply disjoint_left.mpr
    intro w hw hwZ
    exact lean1_shared_no_triangle hc hx dy hz (row_mem.mp hw).2 hxz
      ex ez.symm (row_mem.mp hw).1 (row_mem.mp hwZ).1
  have hdis : Disjoint R (P∪fullRow G z) :=
    disjoint_union_right.mpr ⟨hRX.mono_right hPX,hRZ⟩
  have hs : R∪(P∪fullRow G z)⊆layer G 6 :=
    union_subset (row_sub y) (union_subset (hPX.trans (row_sub x)) (row_sub z))
  have h := card_le_card hs
  rw [card_union_of_disjoint hdis,card_union_of_disjoint hPZ,hP,hZ] at h
  omega

/-- Actual all-loose two-cubic/one-quartic branch. No order or
receipt hypothesis, no small graph enumeration. -/
theorem two_one_critical_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : (layer G 3).card=2)
    (h4 : (layer G 4).card=1)
    (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  classical
  obtain ⟨x,z,hxz,hxzD⟩ := card_eq_two.mp h3
  obtain ⟨a,haD⟩ := card_eq_one.mp h4
  have hx : G.degree x=3 := (mem_layer G x 3).1 (by rw [hxzD]; simp)
  have hz : G.degree z=3 := (mem_layer G z 3).1 (by rw [hxzD]; simp)
  have ha : G.degree a=4 := (mem_layer G a 4).1 (by rw [haD]; simp)
  have hQ : (layer G 6).card≤7 := by
    have he := excess_layers hc
    omega
  let X := fullRow G x
  let Z := fullRow G z
  let A := fullRow G a
  let U := X∪Z
  have hX : X.card=3 := all_loose_row hc hT x hx
  have hZ : Z.card=3 := all_loose_row hc hT z hz
  have hd : Disjoint X Z := two_loose_cubic_disjoint_seven hc hx hz hxz hX hZ hQ
  have hU : U.card=6 := by rw [show U=X∪Z from rfl,card_union_of_disjoint hd,hX,hZ]
  have hUs : U⊆layer G 6 := union_subset (row_sub x) (row_sub z)
  have hAs : A⊆layer G 6 := row_sub a
  obtain ⟨P,hP,hPX,hprivP⟩ := private_two_set hc hx hX
  obtain ⟨T,hT',hTZ,hprivT⟩ := private_two_set hc hz hZ
  have hPA : Disjoint P A := by
    apply disjoint_left.mpr
    intro q hp hq
    have h := hprivP q hp a (row_mem.mp hq).1.symm (by omega)
    rw [h,hx] at ha
    omega
  have hTA : Disjoint T A := by
    apply disjoint_left.mpr
    intro q hp hq
    have h := hprivT q hp a (row_mem.mp hq).1.symm (by omega)
    rw [h,hz] at ha
    omega
  have hPT : Disjoint P T := hd.mono hPX hTZ
  have hPTA : Disjoint (P∪T) A := disjoint_union_left.mpr ⟨hPA,hTA⟩
  have hsub : (P∪T)∪A⊆layer G 6 :=
    union_subset (union_subset (hPX.trans (row_sub x)) (hTZ.trans (row_sub z))) hAs
  have hcap := card_le_card hsub
  rw [card_union_of_disjoint hPTA,card_union_of_disjoint hPT,hP,hT'] at hcap
  have hlo : 2≤A.card := full_neighbours_two hc a
  have hA3 : A.card=3 := by
    by_contra hn
    have hA2 : A.card=2 := by omega
    have hAU : Disjoint A U := by
      apply disjoint_left.mpr
      intro q hq hqU
      rcases mem_union.mp hqU with hqX|hqZ
      · have h := quartic_two_full_private hc ha hA2 q hq x (row_mem.mp hqX).1.symm (by omega)
        rw [h,ha] at hx
        omega
      · have h := quartic_two_full_private hc ha hA2 q hq z (row_mem.mp hqZ).1.symm (by omega)
        rw [h,ha] at hz
        omega
    have h := card_le_card (union_subset hAs hUs)
    rw [card_union_of_disjoint hAU,hU,hA2] at h
    omega
  have hN : (G.neighborFinset a).card=4 := by rw [G.card_neighborFinset_eq_degree,ha]
  obtain ⟨b,hb,hbA⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card<(G.neighborFinset a).card by omega)
  have eab := (G.mem_neighborFinset a b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbA (mem_filter.mpr ⟨hb,h⟩)
  have hb4 : G.degree b≠4 := by
    intro h
    have hm := (mem_layer G b 4).2 h
    rw [haD] at hm
    exact eab.ne (mem_singleton.mp hm).symm
  have hsum := (edge_minimal hc).adj_degree_sum_ge eab
  have hb5 : G.degree b=5 := by have := hc.degree_le_six b; omega
  have hinter : (A∩U).Nonempty := by
    by_contra hn
    have hd' : Disjoint A U := by
      apply disjoint_left.mpr
      intro q hq hqU
      exact hn ⟨q,mem_inter.mpr ⟨hq,hqU⟩⟩
    have h := card_le_card (union_subset hAs hUs)
    rw [card_union_of_disjoint hd',hU,hA3] at h
    omega
  obtain ⟨q,hq⟩ := hinter
  obtain ⟨hqA,hqU⟩ := mem_inter.mp hq
  have hshared : ∀ p∈A.erase q, ∀ w, G.Adj p w → G.degree w≤4 → w=a := by
    rcases mem_union.mp hqU with hqX|hqZ
    · exact quartic_three_full_shared_unique hc ha hb5 eab.symm hA3 hqA
        (row_mem.mp hqX).1.symm (by omega) (by intro h; rw [h,ha] at hx; omega)
    · exact quartic_three_full_shared_unique hc ha hb5 eab.symm hA3 hqA
        (row_mem.mp hqZ).1.symm (by omega) (by intro h; rw [h,ha] at hz; omega)
  have he : Disjoint (A.erase q) U := by
    apply disjoint_left.mpr
    intro p hp hpU
    rcases mem_union.mp hpU with hpX|hpZ
    · have h := hshared p hp x (row_mem.mp hpX).1.symm (by omega)
      rw [h,ha] at hx
      omega
    · have h := hshared p hp z (row_mem.mp hpZ).1.symm (by omega)
      rw [h,ha] at hz
      omega
  have h := card_le_card (union_subset ((erase_subset q A).trans hAs) hUs)
  rw [card_union_of_disjoint he,card_erase_of_mem hqA,hA3,hU] at h
  omega

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.two_loose_cubic_disjoint_seven
#print axioms Main7A2.Lean2Equality.Physical.two_one_critical_impossible
