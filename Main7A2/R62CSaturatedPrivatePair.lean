import Main7A2.R62CPrivateFullRows
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual saturated pair with a single distinct private full row on
each side. Read all vacancies in the physical double-star core. -/
theorem r62c_saturated_private_pair_exclusion (hc : SevenCritical G)
    {s r x y a b p q : V} (R : FiveSaturation G s x y a b)
    (S : FiveSaturation G r x y a b) (hrs : r ≠ s)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y) (hy5 : G.degree y = 5)
    {Y : Finset V} (hs : s ∈ Y) (hp : p ∉ Y) (hq : q ∉ Y) (hpq : p ≠ q)
    (hx : G.neighborFinset x = insert p Y) (hy : G.neighborFinset y = insert q Y)
    (hfull : ∀ v ∈ insert p (insert q Y), G.degree v = 7) : False := by
  classical
  obtain ⟨φ,f,g,hβ,h0,h1,h01⟩ := r62c_specific_saturated_pair hc R S hrs
  let β := φ.colour f
  let D := insert p (insert q Y)
  let Q : ↥D := ⟨s,mem_insert_of_mem (mem_insert_of_mem hs)⟩
  let P := doubleStarCore G x y
  let hP : P ≤ FanRoot G s x := doubleStarCore_le_root x y s
  let ψ := φ.restrict hP
  have exY (i : ↥D) : G.Adj x (i : V) ↔ (i : V) = p ∨ (i : V) ∈ Y := by
    rw [← SimpleGraph.mem_neighborFinset,hx,mem_insert]
  have eyY (i : ↥D) : G.Adj y (i : V) ↔ (i : V) = q ∨ (i : V) ∈ Y := by
    rw [← SimpleGraph.mem_neighborFinset,hy,mem_insert]
  have ye (i : ↥D) (e : G.Adj y (i : V)) : (FanRoot G s x).Adj y (i : V) :=
    fanRoot_adj_of_ne e R.legA.ne.symm hxy.symm
  have xe (i : ↥D) (e : G.Adj x (i : V)) (hi : (i : V) ≠ s) :
      (FanRoot G s x).Adj x (i : V) :=
    (fanRoot_adj_of_ne e.symm hi e.ne.symm).symm
  let A (i : ↥D) (e : G.Adj x (i : V)) : Fin 7 :=
    if hi : (i : V) = s then β else φ.colour (xe i e hi)
  let B (i : ↥D) (e : G.Adj y (i : V)) : Fin 7 := φ.colour (ye i e)
  have hAm (i : ↥D) (e : G.Adj x (i : V)) : ψ.Missing (i : V) (A i e) := by
    intro w ed he
    by_cases hi : (i : V) = s
    · have h : A i e = β := by simp [A,hi]
      change φ.colour (hP ed) = A i e at he
      rcases i with ⟨v,hv⟩
      change v = s at hi
      subst v
      exact hβ (hP ed) (he.trans h)
    · apply φ.proper (hP ed) (xe i e hi).symm ed.1.2.2
      change φ.colour (hP ed) = A i e at he
      exact he.trans (by simp [A,hi,φ.symmetric (xe i e hi)])
  have hBm (i : ↥D) (e : G.Adj y (i : V)) : ψ.Missing (i : V) (B i e) := by
    intro w ed he
    apply φ.proper (hP ed) (ye i e).symm ed.2.2
    change φ.colour (hP ed) = B i e at he
    exact he.trans (φ.symmetric (ye i e))
  have hAI (i j : ↥D) (ei : G.Adj x (i : V)) (ej : G.Adj x (j : V))
      (hi : i ≠ Q) (hj : j ≠ Q) (hij : i ≠ j) : A i ei ≠ A j ej := by
    have hi' : (i : V) ≠ s := fun h => hi (Subtype.ext h)
    have hj' : (j : V) ≠ s := fun h => hj (Subtype.ext h)
    simp only [A,hi',hj',dite_false]
    exact φ.proper _ _ (fun h => hij (Subtype.ext h))
  have hBI (i j : ↥D) (ei : G.Adj y (i : V)) (ej : G.Adj y (j : V))
      (hij : i ≠ j) : B i ei ≠ B j ej :=
    φ.proper (ye i ei) (ye j ej) (fun h => hij (Subtype.ext h))
  have hAB (i : ↥D) (ex : G.Adj x (i : V)) (ey : G.Adj y (i : V)) :
      A i ex ≠ B i ey := by
    intro h
    by_cases hi : (i : V) = s
    · have ha : A i ex = β := by simp [A,hi]
      have hb : φ.colour (ye i ey).symm = β :=
        (φ.symmetric (ye i ey).symm).trans (h.symm.trans ha)
      rcases i with ⟨v,hv⟩
      change v = s at hi
      subst v
      exact hβ (ye ⟨s,hv⟩ ey).symm hb
    · have he : φ.colour (xe i ex hi) = φ.colour (ye i ey) := by simpa [A,B,hi] using h
      exact φ.proper (xe i ex hi).symm (ye i ey).symm hxy
        ((φ.symmetric (xe i ex hi).symm).trans (he.trans (φ.symmetric (ye i ey))))
  let L (i : ↥D) := ψ.retainedMissing univ (i : V)
  have hread (i : ↥D) (c : Fin 7) :
      c ∈ L i ↔ (∃ e : G.Adj x (i : V), A i e = c) ∨
        (∃ e : G.Adj y (i : V), B i e = c) := by
    have hL : c ∈ L i ↔ ψ.Missing (i : V) c := by simp [L,retainedMissing]
    rw [hL]
    by_cases hi : (i : V) ∈ Y
    · have ex := (exY i).2 (.inr hi)
      have ey := (eyY i).2 (.inr hi)
      rw [r56c_full_row_exact hxy ex ey (hfull i i.property) ψ (hAB i ex ey)
        (hAm i ex) (hBm i ey) c]
      simp only [mem_insert,mem_singleton]
      constructor
      · rintro (h | h)
        · exact .inl ⟨ex,h.symm⟩
        · exact .inr ⟨ey,h.symm⟩
      · rintro (⟨e,h⟩ | ⟨e,h⟩)
        · exact .inl h.symm
        · exact .inr h.symm
    · have h := i.property
      change (i : V) ∈ insert p (insert q Y) at h
      rcases mem_insert.mp h with h | h
      · have ex := (exY i).2 (.inl h)
        have ey : ¬ G.Adj y (i : V) := by
          intro e
          exact ((eyY i).1 e).elim (fun h' => hpq (h.symm.trans h')) hi
        have hvy : (i : V) ≠ y := by
          intro he
          have h7 := hfull i i.property
          rw [he,hy5] at h7
          omega
        rw [r62c_singleton_missing_exact ψ (r62c_private_degree_left ex ey hvy (hfull i i.property)) (hAm i ex)]
        constructor
        · intro he
          exact .inl ⟨ex,he.symm⟩
        · rintro (⟨e,he⟩ | ⟨e,_⟩)
          · exact he.symm
          · exact False.elim (ey e)
      · have h' := (mem_insert.mp h).resolve_right hi
        have ey := (eyY i).2 (.inl h')
        have ex : ¬ G.Adj x (i : V) := by
          intro e
          exact ((exY i).1 e).elim (fun h => hpq (h.symm.trans h')) hi
        have hvx : (i : V) ≠ x := by
          intro he
          have h7 := hfull i i.property
          rw [he,R.dy] at h7
          omega
        rw [r62c_singleton_missing_exact ψ (r62c_private_degree_right ex ey hvx (hfull i i.property)) (hBm i ey)]
        constructor
        · intro he
          exact .inr ⟨ey,he.symm⟩
        · rintro (⟨e,_⟩ | ⟨e,he⟩)
          · exact False.elim (ex e)
          · exact he.symm
  have hrow (i : ↥D) : (L i).card = if (i : V) ∈ Y then 2 else 1 := by
    by_cases hi : (i : V) ∈ Y
    · have ex := (exY i).2 (.inr hi)
      have ey := (eyY i).2 (.inr hi)
      have he : L i = {A i ex,B i ey} := by
        ext c
        simp only [hread,mem_insert,mem_singleton]
        constructor
        · rintro (⟨e,h⟩ | ⟨e,h⟩)
          · exact .inl h.symm
          · exact .inr h.symm
        · rintro (h | h)
          · exact .inl ⟨ex,h.symm⟩
          · exact .inr ⟨ey,h.symm⟩
      rw [if_pos hi,he,card_pair (hAB i ex ey)]
    · have h := i.property
      change (i : V) ∈ insert p (insert q Y) at h
      rcases mem_insert.mp h with h | h
      · have ex := (exY i).2 (.inl h)
        have ey : ¬ G.Adj y (i : V) := fun e =>
          ((eyY i).1 e).elim (fun h' => hpq (h.symm.trans h')) hi
        have he : L i = {A i ex} := by
          ext c
          simp only [hread,mem_singleton]
          constructor
          · rintro (⟨e,h⟩ | ⟨e,_⟩)
            · exact h.symm
            · exact False.elim (ey e)
          · intro h
            exact .inl ⟨ex,h.symm⟩
        simp [hi,he]
      · have h' := (mem_insert.mp h).resolve_right hi
        have ey := (eyY i).2 (.inl h')
        have ex : ¬ G.Adj x (i : V) := fun e =>
          ((exY i).1 e).elim (fun h => hpq (h.symm.trans h')) hi
        have he : L i = {B i ey} := by
          ext c
          simp only [hread,mem_singleton]
          constructor
          · rintro (⟨e,_⟩ | ⟨e,h⟩)
            · exact False.elim (ex e)
            · exact h.symm
          · intro h
            exact .inr ⟨ey,h.symm⟩
        simp [hi,he]
  have hmiss (i : ↥D) (c : Fin 7) (h : c ∈ L i) : ψ.Missing (i : V) c := (mem_filter.mp h).2
  let X (c : Fin 7) : Finset ↥D := univ.filter (fun i => (∃ e : G.Adj x (i : V), A i e = c) ∧ i ≠ Q)
  let Z (c : Fin 7) : Finset ↥D := univ.filter (fun i => ∃ e : G.Adj y (i : V), B i e = c)
  have hX (c : Fin 7) : (X c).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨⟨ei,hei⟩,hiq⟩ := (mem_filter.mp hi).2
    obtain ⟨⟨ej,hej⟩,hjq⟩ := (mem_filter.mp hj).2
    by_contra hn
    exact hAI i j ei ej hiq hjq hn (hei.trans hej.symm)
  have hZ (c : Fin 7) : (Z c).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ei,hei⟩ := (mem_filter.mp hi).2
    obtain ⟨ej,hej⟩ := (mem_filter.mp hj).2
    by_contra hn
    exact hBI i j ei ej hn (hei.trans hej.symm)
  have hsub (c : Fin 7) : RowOrientation.occurs L c ⊆
      X c ∪ Z c ∪ (if c = β then {Q} else ∅) := by
    intro i hi
    rcases (hread i c).1 (mem_filter.mp hi).2 with ⟨e,h⟩ | ⟨e,h⟩
    · by_cases hq : i = Q
      · subst i
        have he : c = β := by simpa [A,Q] using h.symm
        simp [he]
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨e,h⟩,hq⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,h⟩))
  have hfreq (c : Fin 7) : (RowOrientation.occurs L c).card ≤ if c = β then 3 else 2 := by
    have h := card_le_card (hsub c)
    have hh := card_union_le (X c) (Z c)
    have hh' := card_union_le (X c ∪ Z c) (if c = β then {Q} else ∅)
    have h1 := hX c
    have h2 := hZ c
    by_cases he : c = β
    · simp only [if_pos he,card_singleton] at h hh' ⊢
      omega
    · simp only [if_neg he,card_empty,add_zero] at h hh' ⊢
      omega
  by_cases hβ2 : (RowOrientation.occurs L β).card ≤ 2
  · apply hc.no_seven_colour (r62c_restore_physical_private hs hp hq hpq hind hx hy ψ L hrow hmiss ?_)
    intro c
    by_cases he : c = β
    · simpa [he] using hβ2
    · simpa [he] using hfreq c
  have hyβ : ¬ φ.Missing y β := by
    intro hm
    have h0 : Z β = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨e,h⟩ := (mem_filter.mp hi).2
      exact hm (ye i e) h
    have hh := card_le_card (hsub β)
    simp [h0] at hh
    have h1 := card_union_le (X β) {Q}
    have h2 := hX β
    simp at h1
    omega
  obtain ⟨m,hmx,hmy⟩ := r55c_three_common_present_fresh hc R φ f g hβ h0 h1 h01 hyβ hy5
  have hne : β ≠ m := fun h => hmx f h
  have hm (i : ↥D) : ¬ ψ.Missing (i : V) m := by
    intro h
    rcases (hread i m).1 (mem_filter.mpr ⟨mem_univ _,h⟩) with ⟨e,h⟩ | ⟨e,h⟩
    · by_cases hi : (i : V) = s
      · exact hne (by simpa [A,hi] using h)
      · exact hmx (xe i e hi) (by simpa [A,hi] using h)
    · exact hmy (ye i e) h
  have hQ : β ∈ L Q := (hread Q β).2 (.inl ⟨R.edge.symm,by simp [A,Q]⟩)
  exact hc.no_seven_colour (r62c_private_triple_terminal hs hp hq hpq hind hx hy ψ L hrow hmiss
    hne (by simpa using hfreq β) (fun c hc => by simpa [hc] using hfreq c) hm Q hQ)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_saturated_private_pair_exclusion
