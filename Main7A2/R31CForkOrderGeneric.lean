import Main7A2.R30CForkFastLookup

open Finset
namespace Main7A2.ForkOrbit
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Strictly increasing integer keys give uniqueness in linear time. -/
def IncreasingFrom (n : Nat) : List Row → Prop
  | [] => True
  | r :: L => n < r.state.code ∧ IncreasingFrom r.state.code L

def increasingBool (n : Nat) : List Row → Bool
  | [] => true
  | r :: L => decide (n < r.state.code) && increasingBool r.state.code L

theorem increasingBool_sound (L : List Row) (n : Nat)
    (h : increasingBool n L = true) : IncreasingFrom n L := by
  induction L generalizing n with
  | nil => trivial
  | cons r L ih =>
    change (decide (n < r.state.code) && increasingBool r.state.code L) = true at h
    by_cases hlt : n < r.state.code
    · exact ⟨hlt,ih _ (by simpa [hlt] using h)⟩
    · simp [hlt] at h

def lastKey (n : Nat) : List Row → Nat
  | [] => n
  | r :: L => lastKey r.state.code L

theorem increasing_append (L R : List Row) (n : Nat)
    (h : IncreasingFrom n L)
    (h' : IncreasingFrom (lastKey n L) R) :
    IncreasingFrom n (L ++ R) := by
  induction L generalizing n with
  | nil => exact h'
  | cons r L ih =>
    exact ⟨h.1,ih _ h.2 h'⟩

theorem key_above {L : List Row} {n : Nat}
    (h : IncreasingFrom n L) {r : Row} (hr : r ∈ L) : n < r.state.code := by
  induction L generalizing n with
  | nil => simp at hr
  | cons s L ih =>
    change n < s.state.code ∧ IncreasingFrom s.state.code L at h
    rcases List.mem_cons.mp hr with he | he
    · simpa only [he] using h.1
    · exact lt_trans h.1 (ih h.2 he)

theorem unique_of_increasing {L : List Row} {n : Nat}
    (h : IncreasingFrom n L) {r s : Row} (hr : r ∈ L) (hs : s ∈ L)
    (he : r.state = s.state) : r = s := by
  induction L generalizing n with
  | nil => simp at hr
  | cons a L ih =>
    change n < a.state.code ∧ IncreasingFrom a.state.code L at h
    rcases List.mem_cons.mp hr with hra | hrt
    · rcases List.mem_cons.mp hs with hsa | hst
      · exact hra.trans hsa.symm
      · exact False.elim ((ne_of_lt (key_above h.2 hst)) (congrArg State.code ((congrArg Row.state hra).symm.trans he)))
    · rcases List.mem_cons.mp hs with hsa | hst
      · exact False.elim ((ne_of_lt (key_above h.2 hrt)) (congrArg State.code ((congrArg Row.state hsa).symm.trans he.symm)))
      · exact ih h.2 hrt hst

theorem find_of_unique (l : List Row) (r : Row) (hr : r ∈ l)
    (hu : ∀ s ∈ l, s.state = r.state → s = r) :
    l.find? (fun s => s.state == r.state) = some r := by
  induction l with
  | nil => simp at hr
  | cons s L ih =>
    by_cases he : s.state = r.state
    · have hs : s = r := hu s (by simp) he
      subst s
      simp
    · have hmem : r ∈ L := by
        rcases List.mem_cons.mp hr with h | h
        · exact False.elim (he (congrArg Row.state h.symm))
        · exact h
      have hU : ∀ t ∈ L, t.state = r.state → t = r :=
        fun t ht => hu t (List.mem_cons_of_mem _ ht)
      have hb : (s.state == r.state) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro ht
        exact he (beq_iff_eq.mp ht)
      simpa only [List.find?_cons,hb,Bool.false_eq_true,ite_false] using ih hmem hU


end Main7A2.ForkOrbit
