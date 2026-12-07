import Main7A2.AuditR75R66PhysicalLockedPair
import Main7A2.AuditR74FourCubicClosed
open Finset Main7 Main7A2.AuditParity Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The seven-colour specialization of R66 Lemma O.1, with the two
fixed complementary edges stated in the original graph. -/
theorem r75_two_locked_supports_impossible (hc : SevenCritical G)
    {x y z s t : V} (hx : G.degree x = 3) (hyz : y ≠ z)
    (ey : G.Adj x y) (ez : G.Adj x z)
    (hfull : ∀ v, G.Adj x v → G.degree v = 7)
    (hs : G.degree s < 7) (ht : G.degree t < 7)
    (hsx : s ≠ x) (htx : t ≠ x)
    (f : G.Adj y s) (g : G.Adj z t)
    (lockY : ∀ (φ : ProperEdgeColouring (FanRoot G x y) 7) (b : Fin 7),
      ¬ φ.Missing x b → ¬ φ.Missing y b →
      φ.colour (cubicStarCore_le_root x y (show (cubicStarCore G x).Adj y s from
        ⟨f,ey.ne.symm,hsx⟩)) = b)
    (lockZ : ∀ (φ : ProperEdgeColouring (FanRoot G x z) 7) (b : Fin 7),
      ¬ φ.Missing x b → ¬ φ.Missing z b →
      φ.colour (cubicStarCore_le_root x z (show (cubicStarCore G x).Adj z t from
        ⟨g,ez.ne.symm,htx⟩)) = b) :
    False := by
  classical
  let N := G.neighborFinset x
  have hN : N.card = 3 := by simpa [N] using hx
  have hyN : y ∈ N := (G.mem_neighborFinset x y).2 ey
  have hzN : z ∈ N := (G.mem_neighborFinset x z).2 ez
  obtain ⟨w,hwN,hwn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,z}:Finset V).card < N.card by rw [card_pair hyz,hN]; decide)
  have hwy : w ≠ y := fun h => hwn (by simp [h])
  have hwz : w ≠ z := fun h => hwn (by simp [h])
  have ew := (G.mem_neighborFinset x w).1 hwN
  have hN' : ({y,z,w}:Finset V) = N := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [hN]
      simp [hyz,hwy.symm,hwz.symm]
  let sup (i : Fin 3) := if i = 0 then y else if i = 1 then z else w
  let tip (i : Fin 3) := if i = 0 then s else t
  let S : LockedCubicStar G x := {
    support := sup
    tip := tip
    inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [sup,hyz.symm,hwy.symm,hwz.symm]
    dx := hx
    es := by
      intro i
      fin_cases i <;> simp [sup,ey,ez,ew]
    exhaust := by
      intro v e
      have hm := (G.mem_neighborFinset x v).2 e
      change v ∈ N at hm
      rw [← hN'] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨0,by simp [sup]⟩
      · exact ⟨1,by simp [sup]⟩
      · exact ⟨2,by simp [sup]⟩
    ds := by
      intro i
      fin_cases i <;> simp [sup,hfull y ey,hfull z ez,hfull w ew]
    dt := by
      intro i hi
      fin_cases i <;> simp_all [tip]
    tip_ne := by
      intro i hi
      fin_cases i <;> simp_all [tip]
    et := by
      intro i hi
      fin_cases i <;> simp_all [sup,tip]
    lock := by
      intro i hi φ b hxb hib
      fin_cases i
      · exact lockY φ b hxb hib
      · exact lockZ φ b hxb hib
      · exact False.elim (hi rfl) }
  exact S.impossible hc

/-- Direct application to the marked six legs in R66 Marked Slack.
No general Kierstead theorem is assumed by this instance. -/
theorem r75_cubic_owner_marked_le_one (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {x : V} (hx : G.degree x = 3) :
    neighboursIn G (MarkedCubicSupports G) x ≤ 1 := by
  classical
  rw [r35c_neighboursIn_card]
  let T := (MarkedCubicSupports G).filter (G.Adj x)
  change (T.card:ℤ) ≤ 1
  by_contra hn
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨hyT,ey⟩ := mem_filter.mp hy
  obtain ⟨hzT,ez⟩ := mem_filter.mp hz
  obtain ⟨_,s,hs,es⟩ := mem_filter.mp hyT
  obtain ⟨_,t,ht,et⟩ := mem_filter.mp hzT
  obtain ⟨hs6,u,hu,esu⟩ := mem_filter.mp hs
  obtain ⟨ht6,v,hv,etv⟩ := mem_filter.mp ht
  have hs' := (mem_degreeClass G s 6).1 hs6
  have ht' := (mem_degreeClass G t 6).1 ht6
  have hfull (w : V) (e : G.Adj x w) : G.degree w = 7 :=
    r68_cubic_neighbours_full hc hS hx e
  have hsx : s ≠ x := by intro h; rw [h] at hs'; omega
  have htx : t ≠ x := by intro h; rw [h] at ht'; omega
  have hux : u ≠ x := by intro h; rw [h] at hu; omega
  have hvx : v ≠ x := by intro h; rw [h] at hv; omega
  apply r75_two_locked_supports_impossible hc hx hyz ey ez hfull
    (by omega : G.degree s < 7) (by omega : G.degree t < 7) hsx htx es et
  · intro φ b hxb hyb
    exact r74_marked_six_stem_rigid hc ey hx (hfull y ey) hs' hu φ b hxb hyb
      (cubicStarCore_le_root x y ⟨es,ey.ne.symm,hsx⟩)
      (cubicStarCore_le_root x y ⟨esu,hsx,hux⟩)
  · intro φ b hxb hzb
    exact r74_marked_six_stem_rigid hc ez hx (hfull z ez) ht' hv φ b hxb hzb
      (cubicStarCore_le_root x z ⟨et,ez.ne.symm,htx⟩)
      (cubicStarCore_le_root x z ⟨etv,htx,hvx⟩)

theorem r75_marked_cubic_total (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (MarkedCubicSupports G).card ≤ (degreeClass G 3).card := by
  classical
  let T := MarkedCubicSupports G
  let C := degreeClass G 3
  have h1 : (T.card:ℤ) ≤ edgesBetween G T C := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ T) : (1:ℤ) ≤ neighboursIn G C w := by
      obtain ⟨_,hp⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1
      exact hp
    simpa using sum_le_sum (s := T) h
  have h2 : edgesBetween G C T ≤ (C.card:ℤ) := by
    unfold edgesBetween
    simpa using sum_le_sum (s := C) (fun x hx => r75_cubic_owner_marked_le_one hc hS ((mem_degreeClass G x 3).1 hx))
  have h := edgesBetween_comm G T C
  change T.card ≤ C.card
  omega
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r75_two_locked_supports_impossible
#print axioms Main7A2.AuditSpecial.r75_cubic_owner_marked_le_one
#print axioms Main7A2.AuditSpecial.r75_marked_cubic_total
