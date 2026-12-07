import Main7A2.CollabMinFourResidualShape
import Main7A2.CollabPaperLibComplementMatching
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residual_fullRow_subset (v : V) : FullRow G v ⊆ degreeClass G 6 :=
  fun q hq => (mem_degreeClass G q 6).2 (mem_filter.mp hq).2

theorem residual_private_disjoint (hc : SixCritical G) {a z : V}
    (ha : G.degree a=4) (hz : G.degree z=4) (hne : z≠a)
    (hr : (FullRow G a).card=2) : Disjoint (FullRow G a) (FullRow G z) := by
  apply disjoint_left.mpr
  intro q hq hqz
  exact hne (quartic_two_full_private hc ha hr q hq z
    ((G.mem_neighborFinset z q).1 (mem_filter.mp hqz).1).symm (by omega))

theorem residual_nin_nonneg (S : Finset V) (v : V) :
    0≤neighboursIn G S v := by rw [r35c_neighboursIn_card]; positivity

theorem residual_quartic_two_no_quartic (hc : SixCritical G)
    {a : V} (hr : neighboursIn G (degreeClass G 6) a=2) :
    neighboursIn G (degreeClass G 4) a=0 := by
  rw [r35c_neighboursIn_card]
  suffices h : (degreeClass G 4).filter (G.Adj a)=∅ by simp [h]
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hd := (mem_degreeClass G v 4).1 (mem_filter.mp hv).1
  have h := six_full_row_of_low hc (mem_filter.mp hv).2 (by omega)
  change 7-(G.degree v:ℤ)≤neighboursIn G (degreeClass G 6) a at h
  omega

theorem residual_eight_rows (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=2) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=4) :
    (∀ v, G.degree v<6 → neighboursIn G (degreeClass G 6) v=3) ∧
    (∀ v, G.degree v=6 → neighboursIn G (degreeClass G 4 ∪ degreeClass G 5) v=3) := by
  let A := degreeClass G 4
  let B := degreeClass G 5
  let Q := degreeClass G 6
  have hA : A.card=2 := h4
  have hB : B.card=2 := h5
  have hQ : Q.card=4 := h6
  have hdis : Disjoint A B := residual_class_disjoint 4 5 (by decide)
  have hqr (q : V) (hq : q∈Q) : neighboursIn G A q+neighboursIn G B q=3 := by
    have hd := (mem_degreeClass G q 6).1 hq
    have hr := residual_row_exact hc hmin q
    change neighboursIn G A q+neighboursIn G B q+neighboursIn G Q q=(G.degree q:ℤ) at hr
    have hs := residual_row_self_card (G:=G) hq
    have hb := residual_row_card (G:=G) (S:=B) q
    have hn : q∉CleanSix G := by
      intro h
      have hz : neighboursIn G A q=0 := by
        rw [r35c_neighboursIn_card]
        suffices h' : A.filter (G.Adj q)=∅ by simp [h']
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have ha4 := (mem_degreeClass G a 4).1 (mem_filter.mp ha).1
        have hh := (mem_filter.mp h).2 a (mem_filter.mp ha).2
        omega
      omega
    have hh := min_four_active_full_three hc hmin hq hn
    change 3≤neighboursIn G Q q at hh
    omega
  have hsum : edgesBetween G A Q+edgesBetween G B Q=12 := by
    rw [edgesBetween_comm G A Q,edgesBetween_comm G B Q]
    change (∑ q∈Q,neighboursIn G A q)+(∑ q∈Q,neighboursIn G B q)=12
    rw [←sum_add_distrib]
    calc
      _ = ∑ _q∈Q,(3:ℤ) := sum_congr rfl hqr
      _ = _ := by simp [hQ,nsmul_eq_mul]
  have hno (a : V) (ha : a∈A) : 3≤neighboursIn G Q a := by
    have ha4 := (mem_degreeClass G a 4).1 ha
    have ht := min_four_full_row_two hc a
    change 2≤neighboursIn G Q a at ht
    by_contra hn
    have har : neighboursIn G Q a=2 := by omega
    have haR : (FullRow G a).card=2 := by
      have h := residual_fullRow_card (G:=G) a
      change neighboursIn G Q a=((FullRow G a).card:ℤ) at h
      omega
    have hAr (z : V) (hz : z∈A) : neighboursIn G Q z=2 := by
      by_cases he : z=a
      · simpa [he] using har
      have hpriv := residual_private_disjoint hc ha4 ((mem_degreeClass G z 4).1 hz) he haR
      have hh := card_le_card (union_subset (residual_fullRow_subset (G:=G) a)
        (residual_fullRow_subset (G:=G) z))
      rw [card_union_of_disjoint hpriv,haR] at hh
      change 2+(FullRow G z).card≤Q.card at hh
      have hlo := min_four_full_row_two hc z
      have hzr := residual_fullRow_card (G:=G) z
      change 2≤neighboursIn G Q z at hlo
      change neighboursIn G Q z=((FullRow G z).card:ℤ) at hzr
      omega
    have hAQ : edgesBetween G A Q=4 := by
      change (∑ z∈A,neighboursIn G Q z)=4
      calc
        _ = ∑ _z∈A,(2:ℤ) := sum_congr rfl hAr
        _ = _ := by simp [hA,nsmul_eq_mul]
    have hBQ : edgesBetween G B Q=8 := by omega
    have hBr (z : V) (hz : z∈B) : neighboursIn G Q z=4 := by
      have he : (∑ z∈B,neighboursIn G Q z)=∑ _z∈B,(4:ℤ) := by
        change edgesBetween G B Q=_
        simp [hBQ,hB,nsmul_eq_mul]
      exact (sum_eq_sum_iff_of_le (fun z _ => (residual_row_card (G:=G) (S:=Q) z).trans (by omega))).mp he z hz
    have hAB : edgesBetween G A B=4 := by
      change (∑ z∈A,neighboursIn G B z)=4
      calc
        _ = ∑ _z∈A,(2:ℤ) := by
          apply sum_congr rfl
          intro z hz
          have h := residual_row_exact hc hmin z
          have hd := (mem_degreeClass G z 4).1 hz
          have hqz := hAr z hz
          have hz0 := residual_quartic_two_no_quartic hc hqz
          change neighboursIn G A z=0 at hz0
          change neighboursIn G A z+neighboursIn G B z+neighboursIn G Q z=(G.degree z:ℤ) at h
          omega
        _ = _ := by simp [hA,nsmul_eq_mul]
    have hBA : edgesBetween G B A≤2 := by
      have h := sum_le_sum (s:=B) (fun z hz => show neighboursIn G A z≤(1:ℤ) by
        have he := residual_row_exact hc hmin z
        change neighboursIn G A z+neighboursIn G B z+neighboursIn G Q z=(G.degree z:ℤ) at he
        have hd := (mem_degreeClass G z 5).1 hz
        have hr := hBr z hz
        have hpos := residual_nin_nonneg (G:=G) B z
        omega)
      simpa [edgesBetween,hB,nsmul_eq_mul] using h
    rw [edgesBetween_comm G B A] at hBA
    omega
  have hLr (z : V) (hz : z∈A∪B) : 3≤neighboursIn G Q z := by
    rcases mem_union.mp hz with h|h
    · exact hno z h
    · exact residual_five_full_three hc hmin h5 ((mem_degreeClass G z 5).1 h)
  have hLc : (A∪B).card=4 := by rw [card_union_of_disjoint hdis,hA,hB]
  have hEq : (∑ _z∈A∪B,(3:ℤ))=∑ z∈A∪B,neighboursIn G Q z := by
    calc
      _ = 12 := by simp [hLc]
      _ = edgesBetween G A Q+edgesBetween G B Q := hsum.symm
      _ = _ := (sum_union hdis).symm
  have hL (z : V) (hz : z∈A∪B) : neighboursIn G Q z=3 :=
    ((sum_eq_sum_iff_of_le hLr).mp hEq z hz).symm
  constructor
  · intro v hv
    have hl := hmin v
    have hd : G.degree v=4 ∨ G.degree v=5 := by omega
    exact hL v (hd.elim (fun h => mem_union_left _ ((mem_degreeClass G v 4).2 h))
      (fun h => mem_union_right _ ((mem_degreeClass G v 5).2 h)))
  · intro v hv
    rw [neighboursIn_disjoint_union G hdis]
    exact hqr v ((mem_degreeClass G v 6).2 hv)

/-- A four-element opposite layer with three neighbours has a unique
non-neighbour. This is the perfect matching in the complement. -/
theorem residual_unique_nonadjacent {S : Finset V} (hS : S.card=4) {v : V}
    (hrow : neighboursIn G S v=3) :
    ∃! w, w∈S ∧ ¬G.Adj v w := by
  have h := card_filter_add_card_filter_not (s:=S) (p:=G.Adj v)
  rw [r35c_neighboursIn_card] at hrow
  have he : (S.filter (fun w=>¬G.Adj v w)).card=1 := by omega
  obtain ⟨w,hw⟩ := card_eq_one.mp he
  refine ⟨w,?_,?_⟩
  · have hh : w∈S.filter (fun w=>¬G.Adj v w) := by rw [hw]; simp
    exact mem_filter.mp hh
  · intro z hz
    have hh : z∈S.filter (fun w=>¬G.Adj v w) := mem_filter.mpr hz
    rw [hw,mem_singleton] at hh
    exact hh

theorem residual_eight_impossible (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=2) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=4) (hn : Fintype.card V=8) : False := by
  classical
  let Q := degreeClass G 6
  let L := degreeClass G 4 ∪ degreeClass G 5
  have hL : L.card=4 := by
    change (degreeClass G 4 ∪ degreeClass G 5).card=4
    rw [card_union_of_disjoint (residual_class_disjoint 4 5 (by decide)),h4,h5]
  obtain ⟨hl,hq⟩ := residual_eight_rows hc hmin h4 h5 h6
  have hpair (v : V) : ∃! w, (G.degree w=6 ↔ G.degree v≠6) ∧ ¬G.Adj v w := by
    by_cases hv : G.degree v=6
    · have he (w : V) : w∈L ↔ G.degree w≠6 := by
        change w∈degreeClass G 4 ∪ degreeClass G 5 ↔ _
        simp only [mem_union,mem_degreeClass]
        have := hmin w
        have := hc.degree_le_six w
        omega
      have hh := residual_unique_nonadjacent (G:=G) hL (hq v hv)
      simpa only [he,hv,ne_eq,not_true_eq_false,iff_false] using hh
    · have hh := residual_unique_nonadjacent (G:=G) h6 (hl v (by have := hc.degree_le_six v; omega))
      simpa only [mem_degreeClass,hv,ne_eq,not_false_eq_true,iff_true] using hh
  let f : V → V := fun v => (hpair v).choose
  have hf (v : V) : (G.degree (f v)=6 ↔ G.degree v≠6) ∧ ¬G.Adj v (f v) :=
    (hpair v).choose_spec.1
  have hfix (v : V) : f v≠v := by
    intro he
    have h := (hf v).1
    rw [he] at h
    by_cases hv : G.degree v=6 <;> simp [hv] at h
  have hi : Function.Involutive f := by
    intro v
    symm
    apply (hpair (f v)).choose_spec.2 v
    have h := hf v
    refine ⟨?_,fun e => h.2 e.symm⟩
    by_cases hv : G.degree v=6 <;> simp_all
  exact hc.no_six_colour (PaperLibRoundRobin.colourable_of_nonadjacent_involution 3 G
    (by omega) f hi hfix (fun v => (hf v).2))

end Main7A2.Collab
#print axioms Main7A2.Collab.residual_eight_rows
#print axioms Main7A2.Collab.residual_eight_impossible
