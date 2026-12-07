import Main7A2.Lean2EqualityCubicPrivacyLight

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
open Main7A2.Lean1R1Physical (owners receipt clean)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Local capacity of a private support: its owner set is a singleton. -/
theorem owner_card_one {a q : V} (ha : G.degree a=3 ∨ G.degree a=4)
    (e : G.Adj a q) (h : ∀ z, G.Adj q z → G.degree z≤4 → z=a) :
    (owners G q).card=1 := by
  have hs : owners G q⊆{a} := by
    intro z hz
    obtain ⟨ez,hd⟩ := owner_mem.mp hz
    exact mem_singleton.mpr (h z ez (by omega))
  have hle := card_le_card hs
  simp only [card_singleton] at hle
  have hp := card_pos.mpr ⟨a,owner_mem.mpr ⟨e.symm,ha⟩⟩
  omega

/-- The already checked two-bad-support exclusion gives two physical
private supports in every loose cubic row. -/
theorem loose_cubic_private_pair (hc : SixCritical G) {a : V}
    (ha : G.degree a=3) (hrow : (fullRow G a).card=3) :
    ∃ p q : V, p≠q ∧ G.Adj a p ∧ G.Adj a q ∧
      G.degree p=6 ∧ G.degree q=6 ∧
      (∀ z, G.degree z≤4 → G.Adj p z → z=a) ∧
      (∀ z, G.degree z≤4 → G.Adj q z → z=a) := by
  classical
  let F := fullRow G a
  let P := F.filter (fun q => ∀ z, G.degree z≤4 → G.Adj q z → z=a)
  have hsub : P⊆F := filter_subset _ _
  have hB : (F\P).card≤1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hn
    obtain ⟨hpF,hpP⟩ := mem_sdiff.mp hp
    obtain ⟨hqF,hqP⟩ := mem_sdiff.mp hq
    have hpbad : ¬ ∀ z, G.degree z≤4 → G.Adj p z → z=a :=
      fun h => hpP (mem_filter.mpr ⟨hpF,h⟩)
    have hqbad : ¬ ∀ z, G.degree z≤4 → G.Adj q z → z=a :=
      fun h => hqP (mem_filter.mpr ⟨hqF,h⟩)
    push Not at hpbad hqbad
    obtain ⟨s,hs,es,hsa⟩ := hpbad
    obtain ⟨t,ht,et,hta⟩ := hqbad
    exact six_cubic_two_bad_supports hc ha (mem_filter.mp hpF).2 (mem_filter.mp hqF).2 hs ht
      ((G.mem_neighborFinset a p).1 (mem_filter.mp hpF).1)
      ((G.mem_neighborFinset a q).1 (mem_filter.mp hqF).1)
      (fun h => hn h.symm) es et hsa hta
  have hpart := card_sdiff_add_card_eq_card hsub
  change F.card=3 at hrow
  have hP : 2≤P.card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p}:Finset V).card<P.card by simp; omega)
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  exact ⟨p,q,fun h => hqn (mem_singleton.mpr h.symm),
    (G.mem_neighborFinset a p).1 (mem_filter.mp hp'.1).1,
    (G.mem_neighborFinset a q).1 (mem_filter.mp hq'.1).1,
    (mem_filter.mp hp'.1).2,(mem_filter.mp hq'.1).2,hp'.2,hq'.2⟩

theorem loose_cubic_receipt_bound (hc : SixCritical G) {a : V}
    (ha : G.degree a=3) (hrow : (fullRow G a).card=3) : 15≤receipt G a := by
  classical
  obtain ⟨p,q,hpq,ep,eq,dp,dq,hp,hq⟩ := loose_cubic_private_pair hc ha hrow
  let F := fullRow G a
  have hpF : p∈F := mem_filter.mpr ⟨(G.mem_neighborFinset a p).2 ep,dp⟩
  have hqF : q∈F := mem_filter.mpr ⟨(G.mem_neighborFinset a q).2 eq,dq⟩
  have hp1 := owner_card_one (Or.inl ha) ep (fun z e hz => hp z hz e)
  have hq1 := owner_card_one (Or.inl ha) eq (fun z e hz => hq z hz e)
  have hqE : q∈F.erase p := mem_erase.mpr ⟨hpq.symm,hqF⟩
  have hrest : ((F.erase p).erase q).card=1 := by
    rw [card_erase_of_mem hqE,card_erase_of_mem hpF,hrow]
  obtain ⟨r,hr⟩ := card_eq_one.mp hrest
  have hrF : r∈F := (mem_erase.mp (mem_erase.mp (show r∈(F.erase p).erase q by rw [hr]; simp)).2).2
  have er := (G.mem_neighborFinset a r).1 (mem_filter.mp hrF).1
  have ham : a∈owners G r := owner_mem.mpr ⟨er.symm,Or.inl ha⟩
  have hlo := card_pos.mpr ⟨a,ham⟩
  have hhi := (owner_capacity hc r).2 a ham ha
  have hpay : 3≤6/(owners G r).card := by
    have h : (owners G r).card=1 ∨ (owners G r).card=2 := by omega
    rcases h with h|h <;> simp [h]
  have h1 := sum_erase_add F (fun x => 6/(owners G x).card) hpF
  have h2 := sum_erase_add (F.erase p) (fun x => 6/(owners G x).card) hqE
  rw [hr,sum_singleton,hq1] at h2
  rw [hp1] at h1
  change 15≤∑ x∈F,6/(owners G x).card
  omega

/-- The already verified quartic-local clauses directly imply the
R1 lower bound (and the two-full bonus). -/
theorem quartic_receipt_bound (hc : SixCritical G) {a : V}
    (ha : G.degree a=4) : 9≤receipt G a := by
  classical
  let F := fullRow G a
  let L := quartic_receipt_local_proved hc
  have hf := L.full_two a ha
  have hpos (q : V) (hq : q∈F) : 0<(owners G q).card := by
    have e := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
    exact card_pos.mpr ⟨a,owner_mem.mpr ⟨e.symm,Or.inr ha⟩⟩
  change 9≤∑ q∈F,6/(owners G q).card
  by_cases h2 : F.card=2
  · have h := sum_congr (g:=fun _ : V => (6:Nat)) rfl
        (fun q hq => by rw [L.two_private a ha h2 q hq] :
          ∀ q∈F, 6/(owners G q).card=6)
    rw [h]
    simp [h2]
  · have h3 : 3≤F.card := by change 2≤F.card at hf; omega
    by_cases hc3 : ∃ q∈F, (owners G q).card=3
    · obtain ⟨q,hq,hq3⟩ := hc3
      have hrest : (∑ p∈F.erase q,6/(owners G p).card)=∑ _p∈F.erase q,(6:Nat) := by
        apply sum_congr rfl
        intro p hp
        simp [L.crowd_private a ha q hq hq3 p (mem_erase.mp hp).2 (mem_erase.mp hp).1]
      have hs := sum_erase_add F (fun p => 6/(owners G p).card) hq
      rw [hrest,hq3] at hs
      simp [card_erase_of_mem hq] at hs
      omega
    · have hpoint (q : V) (hq : q∈F) : 3≤6/(owners G q).card := by
        have hlo := hpos q hq
        have hhi := L.owner_cap a ha q hq
        have hne : (owners G q).card≠3 := fun h => hc3 ⟨q,hq,h⟩
        have h : (owners G q).card=1 ∨ (owners G q).card=2 := by omega
        rcases h with h|h <;> simp [h]
      have hs := sum_le_sum (s:=F) hpoint
      simp at hs
      omega

theorem quartic_two_receipt_bound (hc : SixCritical G) {a : V}
    (ha : G.degree a=4) (hrow : (fullRow G a).card=2) : 12≤receipt G a := by
  classical
  change 12≤∑ q∈fullRow G a,6/(owners G q).card
  have he : (∑ q∈fullRow G a,6/(owners G q).card)=∑ _q∈fullRow G a,(6:Nat) := by
    apply sum_congr rfl
    intro q hq
    simp [(quartic_receipt_local_proved hc).two_private a ha hrow q hq]
  rw [he]
  simp [hrow]

/-- The completed equality branch, now with neither receipt bound
as a hypothesis. -/
theorem equality_four_low_closed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (h3 : 0<(layer G 3).card)
    (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (hlow : (layer G 3).card+(layer G 4).card=4) : False := by
  apply equality_four_low_impossible hc h2 h3 hT hbad hlow
  · intro a ha
    have hd := (mem_layer G a 3).1 ha
    exact loose_cubic_receipt_bound hc hd (all_loose_row hc hT a hd)
  · intro a ha
    exact quartic_receipt_bound hc ((mem_layer G a 4).1 ha)

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.loose_cubic_private_pair
#print axioms Main7A2.Lean2Equality.Physical.loose_cubic_receipt_bound
#print axioms Main7A2.Lean2Equality.Physical.quartic_receipt_bound
#print axioms Main7A2.Lean2Equality.Physical.quartic_two_receipt_bound
#print axioms Main7A2.Lean2Equality.Physical.equality_four_low_closed
