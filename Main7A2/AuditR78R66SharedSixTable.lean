import Main7A2.AuditR78R66PaletteBoundary
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
open NearOrbit
namespace PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

/-- The one-edge part of the R66 elementary palette boundary.
Only one missing colour at the exterior endpoint is required. -/
theorem adjacent_no_missing (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D) (hz : z ∉ D)
    (e : H.Adj u z) (b : Fin 7) (hb : b ∉ A) :
    ∀ m, ¬ T.col.Missing z m := by
  classical
  intro m hm
  let a := T.col.colour e
  have ha : a ∈ A := stem_mem T e
  have force (U : BoundaryTable H D u A) (he : U.col.colour e = a)
      (q : Fin 7) (hq : q ∉ A) (hqm : U.col.Missing z q) : False := by
    have hap : ¬ U.col.Missing z a := fun h =>
      h e.symm ((U.col.symmetric e.symm).trans he)
    have hsep := endpoint_away U hcover hu hz ha hq (.inr ⟨hap,hqm⟩)
    exact hsep (show (U.col.twoColour a q).Adj z u from
      ⟨e.symm,.inl ((U.col.symmetric e.symm).trans he)⟩).reachable
  by_cases h : m ∉ A
  · exact force T rfl m h hm
  · have hma : m ∈ A := by simpa using h
    by_cases hzb : T.col.Missing z b
    · exact force T rfl b hb hzb
    · obtain ⟨U,he,hM,_⟩ := swap_away T hcover hu hz hma hb (.inl ⟨hm,hzb⟩)
      exact force U (he z e) b hb
        ((hM b).2 (by rw [Equiv.swap_apply_right]; exact hm))

end PaletteBoundary
open PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a shared six stem always uses a covered colour, the three
specified vertices form an elementary cover in EVERY actual root table. -/
theorem r78_shared_fan_cover (hc : SevenCritical G)
    {s x y : V} (e : G.Adj s x) (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hyx : y ≠ x) (f : (FanRoot G s x).Adj s y)
    (hlock : ∀ φ : ProperEdgeColouring (FanRoot G s x) 7,
      φ.colour f ∉ commonPresent φ) :
    ElementaryCover (FanRoot G s x) ({s,x,y}:Finset V) := by
  classical
  intro φ c
  have hys : y ≠ s := f.ne.symm
  have hsx : s ≠ x := e.ne
  have hstem : φ.Missing x (φ.colour f) := by
    by_contra hn
    exact hlock φ (mem_filter.mpr ⟨mem_univ _,fun h => h f rfl,hn⟩)
  have hfan : φ.IsVizingFan ({y,x}:Finset V) :=
    .insert .root (by simp) (by simp [hyx]) f hstem
  let A := φ.retainedMissing univ s
  let B := φ.retainedMissing univ x
  let C := φ.retainedMissing univ y
  have hAs := φ.degree_add_fanMissing e s
  have hBx := φ.degree_add_fanMissing e x
  have hCy := φ.degree_add_fanMissing e y
  simp only [hs, true_or, ite_true] at hAs
  simp only [hx, or_true, ite_true] at hBx
  simp only [hy, hys, hyx, or_self, ite_false, Nat.add_zero] at hCy
  have ha : A.card = 2 := by dsimp [A]; omega
  have hb : B.card = 3 := by dsimp [B]; omega
  have hd : C.card = 2 := by dsimp [C]; omega
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro a h1 h2
    exact hc.no_seven_colour ⟨φ.restoreEdge a (mem_filter.mp h1).2 (mem_filter.mp h2).2⟩
  have hAC : Disjoint A C := by
    apply disjoint_left.mpr
    intro a h1 h2
    exact hfan.no_common_missing_with_centre e hc.no_seven_colour
      (by simp : y ∈ ({y,x}:Finset V)) (mem_filter.mp h1).2 (mem_filter.mp h2).2
  obtain ⟨a,haM⟩ := card_pos.mp (show 0 < A.card by omega)
  have hBC : Disjoint B C := by
    apply disjoint_left.mpr
    intro d h1 h2
    exact hfan.missing_disjoint e hc.no_seven_colour (mem_filter.mp haM).2
      (by simp : x ∈ ({y,x}:Finset V)) (by simp : y ∈ ({y,x}:Finset V))
      hyx.symm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hABC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC,hBC⟩
  have hU : A ∪ B ∪ C = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABC,card_union_of_disjoint hAB,ha,hb,hd,card_univ,Fintype.card_fin]
  have hmem : c ∈ A ∪ B ∪ C := by rw [hU]; exact mem_univ _
  have hpair (v w : V) (hv : v ∈ ({s,x,y}:Finset V)) (hw : w ∈ ({s,x,y}:Finset V))
      (h1 : φ.Missing v c) (h2 : φ.Missing w c) : v = w := by
    simp only [mem_insert,mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · rfl
    · exact False.elim (disjoint_left.mp hAB (mem_filter.mpr ⟨mem_univ _,h1⟩) (mem_filter.mpr ⟨mem_univ _,h2⟩))
    · exact False.elim (disjoint_left.mp hAC (mem_filter.mpr ⟨mem_univ _,h1⟩) (mem_filter.mpr ⟨mem_univ _,h2⟩))
    · exact False.elim (disjoint_left.mp hAB (mem_filter.mpr ⟨mem_univ _,h2⟩) (mem_filter.mpr ⟨mem_univ _,h1⟩))
    · rfl
    · exact False.elim (disjoint_left.mp hBC (mem_filter.mpr ⟨mem_univ _,h1⟩) (mem_filter.mpr ⟨mem_univ _,h2⟩))
    · exact False.elim (disjoint_left.mp hAC (mem_filter.mpr ⟨mem_univ _,h2⟩) (mem_filter.mpr ⟨mem_univ _,h1⟩))
    · exact False.elim (disjoint_left.mp hBC (mem_filter.mpr ⟨mem_univ _,h2⟩) (mem_filter.mpr ⟨mem_univ _,h1⟩))
    · rfl
  obtain h | h := mem_union.mp hmem
  · obtain h | h := mem_union.mp h
    · exact ⟨s,⟨by simp,(mem_filter.mp h).2⟩,fun w hw => hpair w s hw.1 (by simp) hw.2 (mem_filter.mp h).2⟩
    · exact ⟨x,⟨by simp,(mem_filter.mp h).2⟩,fun w hw => hpair w x hw.1 (by simp) hw.2 (mem_filter.mp h).2⟩
  · exact ⟨y,⟨by simp,(mem_filter.mp h).2⟩,fun w hw => hpair w y hw.1 (by simp) hw.2 (mem_filter.mp h).2⟩

/-- R66 shared-six table selection, whenever the five root has
a second six-neighbour. No charge or mixed-region hypothesis needed. -/
theorem r78_shared_six_common_table (hc : SevenCritical G)
    {s x y t : V} (e : G.Adj s x) (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hyx : y ≠ x) (f : (FanRoot G s x).Adj s y)
    (ht : G.degree t = 6) (hts : t ≠ s) (ext : G.Adj x t) :
    ∃ φ : ProperEdgeColouring (FanRoot G s x) 7, φ.colour f ∈ commonPresent φ := by
  classical
  by_contra hn
  have hcover := r78_shared_fan_cover hc e hs hx hy hyx f (fun φ h => hn ⟨φ,h⟩)
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  let D : Finset V := {s,x,y}
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ x
  let T : BoundaryTable (FanRoot G s x) D x A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have htx : t ≠ x := by intro h; rw [h,hx] at ht; omega
  have hty : t ≠ y := by intro h; rw [h,hy] at ht; omega
  have htD : t ∉ D := by simp [D,hts,htx,hty]
  have l : (FanRoot G s x).Adj x t := (fanRoot_adj_of_ne ext.symm hts htx).symm
  have hcount := φ.degree_add_fanMissing e x
  simp only [hx,or_true,ite_true] at hcount
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hbA : b ∉ A := by simp [A,hb]
  have htm := remote_missing_card e hts htx φ
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by omega)
  exact adjacent_no_missing T hcover (by simp [D]) htD l b hbA m (mem_filter.mp hm).2

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.PaletteBoundary.adjacent_no_missing
#print axioms Main7A2.AuditSpecial.r78_shared_fan_cover
#print axioms Main7A2.AuditSpecial.r78_shared_six_common_table
