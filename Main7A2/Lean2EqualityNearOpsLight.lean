import Main7A2.Lean2EqualityQuarticOpsLight
import Main7A2.AuditFanMigration

/-! Light reuse of the existing R46C root movement and pivot, the
R87 fixed-root missing-palette identity and the R85 good-slot definition.
The R86 no-vacancy clause is a direct consequence of the checked
R46C retained-arm lemma. -/
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
section Pivot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G P : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
omit [Fintype V] [DecidableRel G.Adj] in
/-- Fan move with roots ordered as leaf, centre, rather than
centre, leaf. All stated vacancies and colours refer to this move. -/
theorem r46c_generic_move_root (φ : ProperEdgeColouring (FanRoot G x y) k)
    (e : G.Adj x y) (f : (FanRoot G x y).Adj y w)
    (hm : φ.Missing x (φ.colour f)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) k,
      (∀ {u v : V} (g : (FanRoot G x y).Adj u v)
        (g' : (FanRoot G w y).Adj u v), ψ.colour g' = φ.colour g) ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} {p : Fin k}, v ≠ y → v ≠ x → φ.Missing v p → ψ.Missing v p) ∧
      (∀ {p : Fin k}, p ≠ φ.colour f → φ.Missing x p → ψ.Missing x p) ∧
      (∀ g : (FanRoot G w y).Adj y x, ψ.colour g = φ.colour f) ∧
      ψ.Missing w (φ.colour f) := by
  classical
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) k := φ.restrict (le_of_eq hrev.symm)
  have f' : (FanRoot G y x).Adj y w := hrev ▸ f
  have hcol : ρ.colour f' = φ.colour f := rfl
  have hm' : ρ.Missing x (ρ.colour f') := fun _ ed he =>
    hm ((le_of_eq hrev.symm) ed) (he.trans hcol)
  obtain ⟨σ,hmove,hfill⟩ := ρ.exists_fanMove e.symm f' hm'
  have hrev' : FanRoot G y w = FanRoot G w y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := w)]
  let ψ : ProperEdgeColouring (FanRoot G w y) k := σ.restrict (le_of_eq hrev'.symm)
  have keep {u v : V} (g : (FanRoot G x y).Adj u v) (g' : (FanRoot G w y).Adj u v) :
      ψ.colour g' = φ.colour g := hmove.colour_kept (hrev ▸ g) (hrev'.symm ▸ g')
  have fill (g : (FanRoot G w y).Adj y x) : ψ.colour g = φ.colour f :=
    (hfill (hrev'.symm ▸ g)).trans hcol
  have hy (p : Fin k) : ψ.Missing y p ↔ φ.Missing y p := by
    constructor
    · intro h
      have h' : σ.Missing y p := fun _ ed he => h (hrev' ▸ ed) he
      exact fun _ ed he => ((hmove.missing_centre p).1 h') (hrev ▸ ed) he
    · intro h
      have h' : ρ.Missing y p := fun _ ed he => h ((le_of_eq hrev.symm) ed) he
      exact fun _ ed he => ((hmove.missing_centre p).2 h') ((le_of_eq hrev'.symm) ed) he
  refine ⟨ψ,keep,hy,?_,?_,fill,?_⟩
  · intro v p hvy hvx h
    have h' : ρ.Missing v p := fun _ ed he => h ((le_of_eq hrev.symm) ed) he
    exact fun _ ed he => (hmove.missing_away hvy hvx h') ((le_of_eq hrev'.symm) ed) he
  · intro p hp h v ed he
    by_cases hv : v = y
    · subst v
      exact hp (he.symm.trans ((ψ.symmetric ed).trans (fill ed.symm)))
    · have ed' : (FanRoot G x y).Adj x v :=
        (fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp ed).1,hv⟩)
      exact h ed' ((keep ed' ed).symm.trans he)
  · have h := AuditMigration.new_leaf_missing hmove f'
    exact fun _ ed he => h ((le_of_eq hrev'.symm) ed) (he.trans hcol.symm)


omit [Fintype V] [DecidableRel G.Adj] in
/-- Move the deleted root to the full support w and refill its
remote leg using the old stem colour. The returned table is a
colouring of the actual new deletion, not an abstract palette. -/
theorem r46c_generic_arm_pivot (φ : ProperEdgeColouring (FanRoot G x y) k)
    (e : G.Adj x y) {w z : V}
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hxa : φ.Missing x (φ.colour f)) (hza : φ.Missing z (φ.colour f)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) k,
      (∀ {u v : V} (h : (FanRoot G x y).Adj u v)
        (h' : (FanRoot G w y).Adj u v), s(u,v) ≠ s(w,z) →
          ψ.colour h' = φ.colour h) ∧
      (∀ p, φ.Missing y p → ψ.Missing y p) ∧
      (∀ {v : V} {p : Fin k}, v ≠ y → v ≠ x → p ≠ φ.colour f →
        φ.Missing v p → ψ.Missing v p) ∧
      (∀ {p : Fin k}, p ≠ φ.colour f → φ.Missing x p → ψ.Missing x p) ∧
      (∀ h : (FanRoot G w y).Adj y x, ψ.colour h = φ.colour f) ∧
      (∀ h : (FanRoot G w y).Adj w z, ψ.colour h = φ.colour f) ∧
      ψ.Missing w (φ.colour g) ∧ ψ.Missing z (φ.colour g) := by
  classical
  obtain ⟨ρ,hkeep,hy,haway,hx,hfill,hw⟩ := r46c_generic_move_root φ e f hxa
  have g' : (FanRoot G w y).Adj w z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1.symm g.ne.symm hzy).symm
  obtain ⟨ψ,hcol,hkeep',hmiss,hwm,hzm⟩ :=
    r46c_generic_recolour ρ g' hw (haway hzy hzx hza)
  refine ⟨ψ,?_,?_,?_,?_,?_,fun _ => hcol,?_,?_⟩
  · intro u v h h' hne
    exact (hkeep' h' hne).trans (hkeep h h')
  · intro p hp
    exact hmiss (.inr ⟨f.ne,hzy.symm⟩) ((hy p).2 hp)
  · intro v p hvy hvx hp hm
    exact hmiss (.inl hp) (haway hvy hvx hm)
  · intro p hp hm
    exact hmiss (.inl hp) (hx hp hm)
  · intro h
    exact (hkeep' h (quartic_pair_ne f.ne hzy.symm)).trans (hfill h)
  · rw [← hkeep g g']; exact hwm
  · rw [← hkeep g g']; exact hzm


end Pivot

section Slots
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The good physical neighbours at a nonfull root of a six-kernel. -/
def GoodSixSlots (F : SimpleGraph V) [DecidableRel F.Adj] (s x : V) : Finset V :=
  (F.neighborFinset s).filter (fun w => w ≠ x ∧ F.degree w = 6 ∧
    ∀ z, z ≠ s → z ≠ x → F.Adj w z → 5 ≤ F.degree z)


variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}
/-- Preservation of every old vacancy on the same root graph
implies equality of the missing palettes, by their fixed size. -/
theorem same_root_missing_eq {k : ℕ} (e : G.Adj x y)
    (φ ψ : ProperEdgeColouring (FanRoot G x y) k) (v : V)
    (hm : ∀ a, φ.Missing v a → ψ.Missing v a) :
    ∀ a, ψ.Missing v a ↔ φ.Missing v a := by
  classical
  have hs : φ.retainedMissing univ v ⊆ ψ.retainedMissing univ v := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,hm a (mem_filter.mp ha).2⟩
  have h1 := φ.degree_add_fanMissing e v
  have h2 := ψ.degree_add_fanMissing e v
  have he : φ.retainedMissing univ v = ψ.retainedMissing univ v :=
    eq_of_subset_of_card_le hs (by omega)
  intro a
  have h : a ∈ ψ.retainedMissing univ v ↔ a ∈ φ.retainedMissing univ v := by rw [he]
  simpa [retainedMissing] using h


/-- Exact R86 interface, discharged by the general retained-arm lemma. -/
theorem retained_arm_no_covered_vacancy {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y w t : V} (e : G.Adj x y) (hx : G.degree x ≤ k) (hy : G.degree y < k)
    (hwx : w ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w t)
    (hf : φ.colour f ∉ AuditGeneralPalette.commonPresent φ)
    (hg : φ.colour g ∉ AuditGeneralPalette.commonPresent φ)
    {a : Fin k} (ha : a ∉ AuditGeneralPalette.commonPresent φ) :
    ¬ φ.Missing t a := by
  intro hm
  exact ha (r46c_retained_arm_missing_subset hG e hx hy hwx.symm htx.symm hty.symm φ f g hf hg hm)
end Slots
end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.r46c_generic_arm_pivot
#print axioms Main7A2.Lean2Equality.Physical.same_root_missing_eq
#print axioms Main7A2.Lean2Equality.Physical.retained_arm_no_covered_vacancy
