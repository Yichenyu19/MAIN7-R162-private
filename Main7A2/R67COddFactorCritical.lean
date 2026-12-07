import Main7A2.R67COddPartition
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
variable {V : Type*} [Fintype V] [dV : DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lift an actual Tutte partition of G-v to the original graph,
putting v in the shore. No blocks or edges are invented. -/
theorem r67c_lift_deleted_partition (v : V) {ι : Type*} [Fintype ι]
    {Z : Finset {w : V // w ≠ v}}
    (P : TuttePartition (G.induce {w : V | w ≠ v}) Z ι) :
    ∃ Z' : Finset V, ∃ P' : TuttePartition G Z' ι,
      v ∈ Z' ∧ Z'.card=Z.card+1 ∧
      ∀ i, (P'.blocks i).card=(P.blocks i).card := by
  classical
  have hV : dV = Classical.decEq V := Subsingleton.elim _ _
  subst dV
  letI : DecidableEq {w : V // w ≠ v} := Classical.decEq _
  let U := {w : V // w ≠ v}
  let emb : U ↪ V := Function.Embedding.subtype _
  let Z' := insert v (Z.map emb)
  let B (i : ι) := (P.blocks i).map emb
  have hvZ : v ∉ Z.map emb := by
    intro h
    obtain ⟨w,_,hw⟩ := mem_map.mp h
    exact w.property hw
  have hc : Z'.card=Z.card+1 := by simp [Z',hvZ]
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a,ha,e⟩ := mem_map.mp hw
    obtain ⟨b,hb,e'⟩ := mem_map.mp hw'
    have he : a=b := emb.injective (e.trans e'.symm)
    exact disjoint_left.mp (P.disjoint hij) ha (he.symm ▸ hb)
  have hcover : univ.biUnion B = univ \ Z' := by
    ext w
    simp only [mem_biUnion,mem_univ,true_and,mem_sdiff]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      intro h
      rcases mem_insert.mp h with he | he
      · exact a.property he
      · obtain ⟨b,hb,hb'⟩ := mem_map.mp he
        have hab : b=a := emb.injective hb'
        have hZ : a ∉ Z := SmallEvenTutte.block_outside P ha
        exact hZ (hab ▸ hb)
    · intro h
      have hw : w ≠ v := fun he => h (by simp [Z',he])
      let a : U := ⟨w,hw⟩
      have ha : a ∉ Z := fun ha => h (mem_insert_of_mem (mem_map.mpr ⟨a,ha,rfl⟩))
      have hm : a ∈ univ.biUnion P.blocks := by
        rw [P.cover]
        exact mem_sdiff.mpr ⟨mem_univ _,ha⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      exact ⟨i,mem_map.mpr ⟨a,hi,rfl⟩⟩
  let P' : TuttePartition G Z' ι :=
    { blocks := B
      disjoint := hdis
      cover := hcover
      noBetween := by
        intro i j hij a ha b hb e
        obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hb
        exact P.noBetween i j hij u hu w hw e }
  exact ⟨Z',P',by simp [Z'],hc,fun i => card_map emb⟩

/-- Every single-vertex deletion of a small odd seven-critical graph
of minimum degree five has a perfect matching. -/
theorem r67c_small_odd_factor_critical (hc : SevenCritical G)
    (hmin : ∀ w, 5 ≤ G.degree w) (hn : Fintype.card V ≤ 13)
    (hodd : Odd (Fintype.card V)) (v : V) :
    ∃ M : (G.induce {w : V | w ≠ v}).Subgraph, M.IsPerfectMatching := by
  classical
  letI : DecidableEq {w : V // w ≠ v} := Classical.decEq _
  let H := G.induce {w : V | w ≠ v}
  letI : DecidableRel H.Adj := Classical.decRel _
  change ∃ M : H.Subgraph, M.IsPerfectMatching
  by_contra hno
  obtain ⟨Z₀,Z,P,ho,hgap⟩ := TuttePartition.exists_odd_of_no_perfectMatching H hno
  obtain ⟨Z',P',hv,hcard,hsize⟩ := r67c_lift_deleted_partition v P
  have ho' (i : _) : Odd (P'.blocks i).card := by rw [hsize]; exact ho i
  obtain ⟨k,hk⟩ := hodd
  have ht := P'.twice_ceiling ho'
  apply r67c_odd_partition_impossible P' hc hmin hn hv ho'
  omega

end Main7A2
#print axioms Main7A2.r67c_lift_deleted_partition
#print axioms Main7A2.r67c_small_odd_factor_critical
