import Main7A2.AuditR111PrivateRows
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

/-- Physical prefix reversal with an extra private terminal at t.
The two central permutations need not be inverses, since the
private terminal receives a new missing colour. -/
theorem reverse_private_rows_split (hc : SevenCritical G)
    (e : G.Adj x s) (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    {t : V} (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t)
    (S : Finset V) (htS : t ∉ S) (hxS : x ∉ S) (hzS : z ∉ S) (hsS : s ∉ S)
    (f : ∀ w ∈ S, (FanRoot G x s).Adj x w)
    (g : ∀ w ∈ S, (FanRoot G x s).Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ρ τ : Equiv.Perm (Fin 7))
    (k : Fin 7) (hmt : φ.Missing t k)
    (hterminal : ρ (φ.colour l) = k)
    (hrow : ∀ w (hw : w ∈ S), ρ (φ.colour (f w hw)) = φ.colour (g w hw))
    (hrowZ : ∀ w (hw : w ∈ S), τ (φ.colour (g w hw)) = φ.colour (f w hw))
    (hfixX : ∀ w (h : (FanRoot G x s).Adj x w), w ∉ S → w ≠ t →
      ρ (φ.colour h) = φ.colour h)
    (hfixZ : ∀ w (h : (FanRoot G x s).Adj z w), w ∉ S →
      τ (φ.colour h) = φ.colour h)
    {a m : Fin 7} (hm : φ.Missing x m) (ha : φ.Missing s a) (hρ : ρ m = a) :
    False := by
  classical
  let π : V → Equiv.Perm (Fin 7) := fun v =>
    if v = x then ρ else if v = z then τ else
      if v = t then Equiv.swap (φ.colour l) k else
      if hv : v ∈ S then Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv))
      else Equiv.refl _
  have πx : π x = ρ := by simp [π]
  have πz : π z = τ := by simp [π,hzx]
  have πt : π t = Equiv.swap (φ.colour l) k := by simp [π,htx,htz]
  have πrow (v : V) (hv : v ∈ S) :
      π v = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) := by
    have h1 : v ≠ x := fun he => hxS (he ▸ hv)
    have h2 : v ≠ z := fun he => hzS (he ▸ hv)
    have h3 : v ≠ t := fun he => htS (he ▸ hv)
    simp [π,h1,h2,h3,hv]
  have πout (v : V) (hvx : v ≠ x) (hvz : v ≠ z) (hvt : v ≠ t) (hv : v ∉ S) :
      π v = Equiv.refl _ := by simp [π,hvx,hvz,hvt,hv]
  have πs : π s = Equiv.refl _ := πout s e.ne.symm hzs.symm hts.symm hsS
  have outside (u v : V) (h : (FanRoot G x s).Adj u v)
      (hux : u ≠ x) (huz : u ≠ z) (hvx : v ≠ x) (hvz : v ≠ z) :
      π u (φ.colour h) = φ.colour h := by
    by_cases hu : u ∈ S
    · rw [πrow u hu]
      have h1 : φ.colour h ≠ φ.colour (f u hu) := by
        rw [φ.symmetric (f u hu)]
        exact φ.proper h (f u hu).symm hvx
      have h2 : φ.colour h ≠ φ.colour (g u hu) := by
        rw [φ.symmetric (g u hu)]
        exact φ.proper h (g u hu).symm hvz
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · by_cases hut : u = t
      · subst u
        rw [πt]
        have h1 : φ.colour h ≠ φ.colour l := by
          rw [φ.symmetric l]
          exact φ.proper h l.symm hvx
        exact Equiv.swap_apply_of_ne_of_ne h1 (fun he => hmt h he)
      · rw [πout u hux huz hut hu]
        rfl
  have rootX (v : V) (h : (FanRoot G x s).Adj x v) :
      π x (φ.colour h) = π v (φ.colour h) := by
    rw [πx]
    have hvx := h.ne.symm
    have hvz : v ≠ z := fun he => hn (he ▸ (fanRoot_adj_iff.mp h).1)
    by_cases hv : v ∈ S
    · rw [πrow v hv]
      change ρ (φ.colour (f v hv)) = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) (φ.colour (f v hv))
      rw [Equiv.swap_apply_left]
      exact hrow v hv
    · by_cases hvt : v = t
      · subst v
        rw [πt]
        change ρ (φ.colour l) = Equiv.swap (φ.colour l) k (φ.colour l)
        rw [Equiv.swap_apply_left]
        exact hterminal
      · rw [πout v hvx hvz hvt hv]
        exact hfixX v h hv hvt
  have rootZ (v : V) (h : (FanRoot G x s).Adj z v) :
      π z (φ.colour h) = π v (φ.colour h) := by
    rw [πz]
    have hvz := h.ne.symm
    have hvx : v ≠ x := fun he => hn (he ▸ (fanRoot_adj_iff.mp h).1.symm)
    by_cases hv : v ∈ S
    · rw [πrow v hv]
      change τ (φ.colour (g v hv)) = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) (φ.colour (g v hv))
      rw [Equiv.swap_apply_right]
      exact hrowZ v hv
    · have hvt : v ≠ t := fun he => hpriv (he ▸ (fanRoot_adj_iff.mp h).1)
      rw [πout v hvx hvz hvt hv]
      exact hfixZ v h hv
  have compat (u v : V) (h : (FanRoot G x s).Adj u v) :
      π u (φ.colour h) = π v (φ.colour h) := by
    by_cases hux : u = x
    · subst u; exact rootX v h
    by_cases huz : u = z
    · subst u; exact rootZ v h
    by_cases hvx : v = x
    · subst v; rw [φ.symmetric h]; exact (rootX u h.symm).symm
    by_cases hvz : v = z
    · subst v; rw [φ.symmetric h]; exact (rootZ u h.symm).symm
    have h1 := outside u v h hux huz hvx hvz
    have h2 := outside v u h.symm hvx hvz hux huz
    rw [← φ.symmetric h] at h2
    exact h1.trans h2.symm
  let ψ := permuteAt φ π compat
  have hx : ψ.Missing x a := by
    have h := (permuteAt_missing φ π compat x m).2 hm
    rw [πx,hρ] at h
    exact h
  have hs : ψ.Missing s a := by
    have h := (permuteAt_missing φ π compat s a).2 ha
    rw [πs] at h
    exact h
  exact hc.no_seven_colour ⟨ψ.restoreEdge a hx hs⟩


end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.reverse_private_rows_split
