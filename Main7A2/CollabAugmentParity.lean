import Main7A2.CollabAugmentTutte
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}

/-- In an even graph, a Tutte violator has deficiency at least two. -/
theorem even_tutte_gap {H : SimpleGraph V} (he : Even (Nat.card V))
    {U : Set V} (hu : H.IsTutteViolator U) :
    U.ncard+2 ≤ ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  classical
  have hpar := SimpleGraph.odd_ncard_oddComponents ((⊤ : H.Subgraph).deleteVerts U).coe
  have hcard : Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
    rw [Nat.card_coe_set_eq]
    change (Set.univ \ U).ncard + U.ncard = Nat.card V
    rw [← Set.compl_eq_univ_sdiff]
    exact Set.ncard_compl_add_ncard U
  unfold SimpleGraph.IsTutteViolator at hu
  by_contra hn
  have heq : ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard = U.ncard+1 := by omega
  by_cases hodd : Odd U.ncard
  · have hne : ¬ Odd (((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard) := by
      rw [heq]
      obtain ⟨k,hk⟩ := hodd
      rintro ⟨j,hj⟩
      omega
    have hodd' : Odd (Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts) := by
      obtain ⟨k,hk⟩ := hodd
      obtain ⟨j,hj⟩ := he
      refine ⟨j-k-1,?_⟩
      omega
    exact hne (hpar.mpr hodd')
  · have huEven := Nat.not_odd_iff_even.mp hodd
    have ho : Odd (((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard) := by
      rw [heq]
      obtain ⟨k,hk⟩ := huEven
      exact ⟨k,by omega⟩
    obtain ⟨k,hk⟩ := hpar.mp ho
    obtain ⟨j,hj⟩ := huEven
    obtain ⟨l,hl⟩ := he
    omega

/-- In the reserve augmentation a Tutte violator avoids both the
new vertex and the previous exposed vertex, and is exactly tight
at deficiency two. -/
theorem augment_violator_saturated {A : Set V} {a : V}
    (hm : M.IsMatching) (hv : M.verts = {v | v ≠ a})
    (U : Set (Option V)) (hu : (reserveAugment G A).IsTutteViolator U) :
    none ∉ U ∧ some a ∉ U ∧
      ((⊤ : (reserveAugment G A).Subgraph).deleteVerts U).coe.oddComponents.ncard = U.ncard+2 := by
  classical
  obtain ⟨N,hN,hverts⟩ := augment_two_exposed (A := A) hm hv
  -- Cardinal parity is taken with the finite subtype instance below.
  have hcard : N.verts.ncard + 2 = Nat.card (Option V) := by
    have h := Set.ncard_add_ncard_compl N.verts
    rw [hverts] at h
    simpa using h
  have he : Even (Nat.card (Option V)) := by
    have hE : Even N.verts.ncard := by
      letI : Fintype N.verts := Fintype.ofFinite _
      simpa [← Nat.card_eq_fintype_card] using hN.even_card
    obtain ⟨k,hk⟩ := hE
    exact ⟨k+1,by omega⟩
  have hlo := even_tutte_gap he hu
  have hhi := matching_tutte_union_bound hN U
  rw [hverts] at hhi
  have hnone : none ∉ U := by
    intro h
    have hh := augment_deleted_reserve_bound (A := A) hm hv U h
    omega
  have hsome : some a ∉ U := by
    intro h
    have heq : U ∪ ({none,some a} : Set (Option V)) = U ∪ {none} := by
      ext v
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      aesop
    rw [heq] at hhi
    have h := Set.ncard_union_le U ({none} : Set (Option V))
    rw [Set.ncard_singleton] at h
    omega
  have h := Set.ncard_union_le U ({none,some a} : Set (Option V))
  have hp : ({none,some a} : Set (Option V)).ncard = 2 := by simp
  rw [hp] at h
  exact ⟨hnone,hsome,by omega⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.even_tutte_gap
#print axioms Main7A2.Collab.augment_violator_saturated
