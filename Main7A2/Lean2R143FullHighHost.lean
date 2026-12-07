import Main7A2.Lean2R143FullHighRetainedCore
import Main7A2.CrossGroupMixedCapacityFromOriginal
import Main7A2.CrossGroupMixedRangeLight
import Main7A2.CrossGroupMixedFiveSixCrossBudget

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.Lean2R143
open Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R92 full-high host construction, uniformly for all five populations.
The two original row bounds are explicit (R95 and R46); every other
matching, partition, capacity, range and odd-core input is derived. -/
theorem full_high_host_data (hc : SevenCritical G)
    (hS : defectSum G=2) (hmin : ∀ v, 4≤G.degree v)
    (x : V) (hx : G.degree x=5) (hfive : ∀ v, G.degree v=5 → v=x)
    (k : ℕ)
    (hA : (univ.filter (fun v : V => G.degree v=4)).card=k)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hcases : (k=2 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=0 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=1)) ∨
      (k=3 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=1 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=2 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=5)))
    (hfull : ∀ a, G.degree a≤5 → ∀ q, G.Adj a q → G.degree q=7)
    (hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2)
    (hshare : ∀ a, G.degree a=4 → ((G.neighborFinset a).filter
      (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) :
    ∃ M : G.Subgraph, ∃ E : Finset V, M.IsMatching ∧
      (∀ e∈E, G.degree e=6) ∧ E.card≤1 ∧ M.verts=(↑(univ\E) : Set V) ∧
      let H := G.deleteEdges M.edgeSet
      letI : DecidableRel H.Adj := Classical.decRel _
      let R := univ.filter (fun v : V => H.degree v=6)
      Fintype.card V≤18 ∧ R.card≤10 ∧ (∀ v, H.degree v≤6) ∧
      2*edgeCount H-5*vertexCount (V:=V)=2+(E.card:ℤ) ∧
      (∀ X : Finset V, Disjoint X R →
        (∑ v∈X,(5-(H.degree v:ℤ))) ≤
          ((R.filter (fun q => ∃ v∈X, H.Adj q v)).card:ℤ)) ∧
      (E.card≠0 → (H.induce (↑R : Set V)).Connected ∧
        ∀ v∉R, 5-(H.degree v:ℤ)<neighboursIn H R v) ∧
      H.degree x=4 ∧ (∀ v, G.degree v=4 → H.degree v=3) := by
  classical
  let A := univ.filter (fun v : V => G.degree v=4)
  let Q := univ.filter (fun v : V => G.degree v=7)
  let W := univ.filter (fun v : V => G.degree v=6)
  let L := insert x A
  let xx : ↥L := ⟨x,mem_insert_self _ _⟩
  have hAk : A.card=k := hA
  have hQk : Q.card=2*k+3 := hQ
  change (k=2 ∧ (W.card=0 ∨ W.card=1)) ∨
    (k=3 ∧ (W.card=1 ∨ W.card=2 ∨ W.card=5)) at hcases
  have hk : k=2 ∨ k=3 := hcases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hxA : x∉A := by
    intro h
    have h4 := (mem_filter.mp h).2
    omega
  have hL : L.card=k+1 := by
    change (insert x A).card=k+1
    rw [card_insert_of_notMem hxA,hAk]
  have hfour (a : ↥L) (ha : a≠xx) : G.degree (a:V)=4 := by
    have ham := a.property
    change (a:V)∈insert x A at ham
    rcases mem_insert.mp ham with h|h
    · exact False.elim (ha (Subtype.ext h))
    · exact (mem_filter.mp h).2
  have hLdeg (v : V) (hv : v∈L) : G.degree v=4 ∨ G.degree v=5 := by
    change v∈insert x A at hv
    rcases mem_insert.mp hv with h|h
    · exact Or.inr (h.symm ▸ hx)
    · exact Or.inl (mem_filter.mp h).2
  have hWdeg (v : V) (hv : v∈W) : G.degree v=6 := (mem_filter.mp hv).2
  have hLQ : Disjoint L Q := by
    apply disjoint_left.mpr
    intro v hv hq
    have h := hLdeg v hv
    have h7 := (mem_filter.mp hq).2
    omega
  have hLW : Disjoint L W := by
    apply disjoint_left.mpr
    intro v hv hw
    have h := hLdeg v hv
    have h6 := hWdeg v hw
    omega
  have hQW : Disjoint Q W := by
    apply disjoint_left.mpr
    intro v hq hw
    have h7 := (mem_filter.mp hq).2
    have h6 := hWdeg v hw
    omega
  have hcover : L∪Q∪W=univ := by
    ext v
    simp only [mem_univ,iff_true,mem_union]
    have hlo := hmin v
    have hhi := hc.max_degree_le v
    have hd : G.degree v=4 ∨ G.degree v=5 ∨ G.degree v=6 ∨ G.degree v=7 := by omega
    rcases hd with h|h|h|h
    · exact Or.inl (Or.inl (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · exact Or.inl (Or.inl (mem_insert.mpr (Or.inl (hfive v h))))
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hN : Fintype.card V=3*k+4+W.card := by
    have hh := congrArg Finset.card hcover
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hLW,hQW⟩),
      card_union_of_disjoint hLQ,hL,hQk,card_univ] at hh
    omega
  have hfullL (a : ↥L) (q : V) (e : G.Adj (a:V) q) : G.degree q=7 := by
    have hd := hLdeg a a.property
    exact hfull a (by omega) q e
  have hcapL : ∀ q∈Q, (univ.filter (fun a : ↥L => G.Adj (a:V) q)).card≤2 := by
    intro q hq
    let T := univ.filter (fun a : ↥L => G.Adj (a:V) q)
    have hs : T.image Subtype.val ⊆
        (univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      have hd := hLdeg a a.property
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(mem_filter.mp ha).2.symm⟩
    have hh := card_le_card hs
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    exact hh.trans (hcap q (mem_filter.mp hq).2)
  have hbudget : ∀ a : ↥L, a≠xx →
      ((G.neighborFinset (a:V))∩((univ.erase xx).erase a).biUnion
        (fun b : ↥L => G.neighborFinset (b:V))).card≤2 := by
    intro a ha
    apply le_trans (card_le_card _) (hshare a (hfour a ha))
    intro q hq
    obtain ⟨hqA,hqB⟩ := mem_inter.mp hq
    obtain ⟨b,hb,hbq⟩ := mem_biUnion.mp hqB
    have hba : (b:V)≠(a:V) := fun he => (mem_erase.mp hb).1 (Subtype.ext he)
    have hbx : b≠xx := (mem_erase.mp (mem_erase.mp hb).2).1
    exact mem_filter.mpr ⟨hqA,b,hfour b hbx,hba,(G.mem_neighborFinset _ _).1 hbq⟩
  have hI : W.card=5 → (∑ w∈W,(Q.filter (G.Adj w)).card)≤10 := by
    intro hw
    have hk3 : k=3 := by rcases hcases with ⟨h,hw0|hw1⟩|⟨h,_⟩ <;> omega
    have hL4 : L.card=4 := by omega
    have hQ9 : Q.card=9 := by omega
    exact five_six_cross_budget hc L W xx hL4 hx hfour hQ9 hw hWdeg hcover hfullL hcapL hbudget
  obtain ⟨M,hm,E,hE,hEc,hMV⟩ := actual_full_high_population_matching hc L W xx k
    hcases hL hx hfour hfullL hWdeg hQk hcover hcapL hbudget hI
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  let R := univ.filter (fun v : V => H.degree v=6)
  have hEdeg (e : V) (he : e∈E) : G.degree e=6 := hWdeg e (hE he)
  have hp := retained_profile_bounds_light hc hm E hEdeg hMV hmin hEc hS k W.card
    hcases hN hQk
  have hquartic : (univ.filter (fun v : V => G.degree v=4)).card≤3 := by omega
  have hC := capacity_from_original hc hm E hEdeg hMV hmin x hx hfive hquartic hfull hcap hshare
  have hW5 : W.card≤5 := by rcases hcases with ⟨h,hw|hw⟩|⟨h,hw|hw|hw⟩ <;> omega
  have hoddW (he : E.card≠0) : W.card≤2 := by
    have h1 : E.card=1 := by omega
    letI : Fintype M.verts := Fintype.ofFinite M.verts
    have hEvenM : Even M.verts.ncard := by
      rw [Set.ncard_eq_toFinset_card]
      exact hm.even_card
    have hEvenSet : Even ((↑((Finset.univ : Finset V)\E) : Set V).ncard) := by
      rw [← hMV]
      exact hEvenM
    have hEvenRest : Even (((Finset.univ : Finset V)\E).card) := by
      simpa only [Set.ncard_coe_finset] using hEvenSet
    obtain ⟨r,hr⟩ := hEvenRest
    have hsum := card_sdiff_add_card_eq_card (subset_univ E)
    rw [hr,h1,card_univ] at hsum
    rcases hcases with ⟨h,hw|hw⟩|⟨h,hw|hw|hw⟩ <;> omega
  have hodd (he : E.card≠0) : (H.induce (↑R : Set V)).Connected ∧
      ∀ v∉R, 5-(H.degree v:ℤ)<neighboursIn H R v := by
    refine ⟨?_,?_⟩
    · exact odd_retained_full_core_connected hc k hk L W E xx hL hx hfour hWdeg
        (hoddW he) hQk hcover hfullL hmin M hm hE hMV
    · exact full_high_strict_cut_light_v3 hc L W E xx hLW hQW hx hfour hWdeg
        hW5 hcover hfullL hm hE hMV hmin
  have hx4 : H.degree x=4 := (retained_classes_light hc hm E hEdeg hMV hmin x).2.2.1.mpr hx
  have hA3 (v : V) (hv : G.degree v=4) : H.degree v=3 :=
    (retained_classes_light hc hm E hEdeg hMV hmin v).2.1.mpr hv
  exact ⟨M,E,hm,hEdeg,hEc,hMV,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hC,hodd,hx4,hA3⟩

end Main7A2.Lean2R143
#print axioms Main7A2.Lean2R143.full_high_host_data

