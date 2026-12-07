import Main7A2.R75CReservePhysicalClosed
import Main7A2.CollabAugmentTutte
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Project a set of old vertices from the option augmentation. -/
def reservePull {q q' : V} (B : Finset (Option {v : V // v≠q ∧ v≠q'})) : Finset V :=
  (univ.filter (fun v : {v : V // v≠q ∧ v≠q'} => some v ∈ B)).map
    (Function.Embedding.subtype _)

theorem reservePull_mem {q q' : V}
    {B : Finset (Option {v : V // v≠q ∧ v≠q'})} {v : V} :
    v ∈ reservePull B ↔ ∃ h : v≠q ∧ v≠q', some (⟨v,h⟩ : {v : V // v≠q ∧ v≠q'}) ∈ B := by
  classical
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    exact ⟨w.property,(mem_filter.mp hw).2⟩
  · rintro ⟨h,hv⟩
    exact mem_map.mpr ⟨⟨v,h⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem reservePull_card {q q' : V}
    {B : Finset (Option {v : V // v≠q ∧ v≠q'})} (h : none ∉ B) :
    (reservePull B).card=B.card := by
  classical
  unfold reservePull
  rw [card_map]
  let f : {v : V // v≠q ∧ v≠q'} ↪ Option {v : V // v≠q ∧ v≠q'} :=
    ⟨some,Option.some_injective _⟩
  have he : (univ.filter (fun v : {v : V // v≠q ∧ v≠q'} => some v ∈ B)).map f=B := by
    ext w
    cases w with
    | none => simp [f,h]
    | some v => simp [f,mem_map,mem_filter]
  have hh := congrArg Finset.card he
  rwa [card_map] at hh

/-- Direct projection of actual augmented odd components. No
component merging formula is required: a subset of the odd blocks
not containing none suffices for the physical contradiction. -/
theorem r76c_physical_from_augmented {q q' : V} (hne : q≠q')
    (Z : Finset (Option {v : V // v≠q ∧ v≠q'})) (hz : none ∉ Z)
    {ι : Type*} [Fintype ι]
    (P : TuttePartition (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
      {v | (v : V) ∈ ReserveFive G q}) Z ι)
    (hgap : Z.card+2 ≤ (univ.filter (fun i => Odd (P.blocks i).card)).card) :
    ∃ I : Finset ι, Nonempty (ReserveObstruction G q q' I) := by
  classical
  letI : DecidableEq (Option {v : V // v≠q ∧ v≠q'}) := Classical.decEq _
  let T := univ.filter (fun i : ι => Odd (P.blocks i).card)
  let K := T.filter (fun i => none ∈ P.blocks i)
  let L := T.filter (fun i => none ∉ P.blocks i)
  have hK : K.card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hne
    exact disjoint_left.mp (P.disjoint hne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hsplit := card_filter_add_card_filter_not (s := T) (fun i => none ∈ P.blocks i)
  change K.card+L.card=T.card at hsplit
  change Z.card+2≤T.card at hgap
  have hL : Z.card+1≤L.card := by omega
  obtain ⟨I,hIL,hI⟩ := exists_subset_card_eq hL
  let U := reservePull Z
  let S := insert q (insert q' U)
  have hqU : q ∉ U := by
    intro h
    obtain ⟨hh,_⟩ := reservePull_mem.mp h
    exact hh.1 rfl
  have hq'U : q' ∉ U := by
    intro h
    obtain ⟨hh,_⟩ := reservePull_mem.mp h
    exact hh.2 rfl
  have hSc : S.card=Z.card+2 := by
    unfold S
    rw [card_insert_of_notMem (by simp [hne,hqU]),card_insert_of_notMem hq'U,reservePull_card hz]
  let B (i : I) := reservePull (P.blocks i.val)
  have hLmem (i : I) : i.val ∈ L := hIL i.property
  have hnone (i : I) : none ∉ P.blocks i.val := (mem_filter.mp (hLmem i)).2
  have hodd (i : I) : Odd (P.blocks i.val).card := (mem_filter.mp (mem_filter.mp (hLmem i)).1).2
  have hout (i : ι) {w : Option {v : V // v≠q ∧ v≠q'}} (hw : w ∈ P.blocks i) : w ∉ Z := by
    intro h
    have hm : w ∈ univ.biUnion P.blocks := mem_biUnion.mpr ⟨i,mem_univ _,hw⟩
    rw [P.cover] at hm
    exact (mem_sdiff.mp hm).2 h
  have hclosed (i : ι) {x y : Option {v : V // v≠q ∧ v≠q'}}
      (hx : x ∈ P.blocks i) (hy : y ∉ Z)
      (e : (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
        {v | (v : V) ∈ ReserveFive G q}).Adj x y) : y ∈ P.blocks i := by
    have hm : y ∈ univ.biUnion P.blocks := by
      rw [P.cover]
      exact mem_sdiff.mpr ⟨mem_univ _,hy⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    by_cases he : i=j
    · rwa [he]
    · exact False.elim (P.noBetween i j he x hx y hj e)
  refine ⟨I, ⟨{
    shore := S
    blocks := B
    left_mem := by simp [S]
    right_mem := by simp [S]
    count := ?_
    disjoint := ?_
    outside := ?_
    odd := ?_
    closed := ?_
    no_reserve := ?_ }⟩⟩
  · rw [Fintype.card_coe,hI,hSc]
  · intro i j hij
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨h,hv'⟩ := reservePull_mem.mp hv
    obtain ⟨_,hw'⟩ := reservePull_mem.mp hw
    exact disjoint_left.mp (P.disjoint (fun he => hij (Subtype.ext he))) hv' hw'
  · intro i
    apply disjoint_left.mpr
    intro v hv hs
    obtain ⟨h,hv'⟩ := reservePull_mem.mp hv
    have hvU : v∉U := by
      intro hvU
      obtain ⟨_,hu⟩ := reservePull_mem.mp hvU
      exact hout i.val hv' hu
    simp only [S,mem_insert] at hs
    exact hs.elim h.1 (fun hh => hh.elim h.2 hvU)
  · intro i
    change Odd (reservePull (P.blocks i.val)).card
    rw [reservePull_card (hnone i)]
    exact hodd i
  · intro i v hv w e
    by_cases hw : w∈S
    · exact Or.inl hw
    right
    obtain ⟨h,hv'⟩ := reservePull_mem.mp hv
    have hwne : w≠q ∧ w≠q' := by
      constructor
      · intro he
        exact hw (by simp [S,he])
      · intro he
        exact hw (by simp [S,he])
    let x : {v : V // v≠q ∧ v≠q'} := ⟨v,h⟩
    let y : {v : V // v≠q ∧ v≠q'} := ⟨w,hwne⟩
    have hyZ : some y ∉ Z := by
      intro hy
      exact hw (mem_insert_of_mem (mem_insert_of_mem (reservePull_mem.mpr ⟨hwne,hy⟩)))
    have e' : (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
      {v | (v : V) ∈ ReserveFive G q}).Adj (some x) (some y) := e
    exact reservePull_mem.mpr ⟨hwne,hclosed i.val hv' hyZ e'⟩
  · intro i v hv hr
    obtain ⟨h,hv'⟩ := reservePull_mem.mp hv
    let x : {v : V // v≠q ∧ v≠q'} := ⟨v,h⟩
    have e : (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
      {v | (v : V) ∈ ReserveFive G q}).Adj (some x) none := hr
    exact hnone i (hclosed i.val hv' hz e)

end Main7A2
#print axioms Main7A2.reservePull_card
#print axioms Main7A2.r76c_physical_from_augmented
