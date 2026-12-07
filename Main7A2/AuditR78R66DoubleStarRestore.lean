import Main7A2.AuditR78R66SharedSixTable
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Both independent owner stars are physically deleted, with all
other edges retained. -/
def doubleStarCore (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  cubicStarCore (cubicStarCore G x) y

/-- The exact partially restored table of R66 shared_six.tex.
A common row carries two distinct labels, not two independent copies. -/
structure DoubleStarTable (G : SimpleGraph V) (x y s : V) where
  col : ProperEdgeColouring (doubleStarCore G x y) 7
  a : V → Fin 7
  b : V → Fin 7
  a_missing : ∀ v, G.Adj x v → v ≠ s → col.Missing v (a v)
  b_missing : ∀ v, G.Adj y v → col.Missing v (b v)
  a_inj : ∀ v w, G.Adj x v → G.Adj x w → v ≠ s → w ≠ s →
    v ≠ w → a v ≠ a w
  b_inj : ∀ v w, G.Adj y v → G.Adj y w → v ≠ w → b v ≠ b w
  compatible : ∀ v, G.Adj x v → G.Adj y v → v ≠ s → a v ≠ b v

namespace DoubleStarTable
variable {x y s : V} (T : DoubleStarTable G x y s)

def U : Finset (Fin 7) := ((G.neighborFinset x).erase s).image T.a
def Vpal : Finset (Fin 7) := (G.neighborFinset y).image T.b

theorem U_card (ex : G.Adj x s) :
    T.U.card = G.degree x - 1 := by
  classical
  unfold U
  rw [card_image_of_injOn]
  · rw [card_erase_of_mem ((G.mem_neighborFinset x s).2 ex),
      SimpleGraph.card_neighborFinset_eq_degree]
  · intro v hv w hw h
    by_contra hn
    exact T.a_inj v w ((G.mem_neighborFinset x v).1 (mem_erase.mp hv).2)
      ((G.mem_neighborFinset x w).1 (mem_erase.mp hw).2)
      (mem_erase.mp hv).1 (mem_erase.mp hw).1 hn h

theorem Vpal_card : T.Vpal.card = G.degree y := by
  classical
  unfold Vpal
  rw [card_image_of_injOn,SimpleGraph.card_neighborFinset_eq_degree]
  intro v hv w hw h
  by_contra hn
  exact T.b_inj v w ((G.mem_neighborFinset y v).1 hv)
    ((G.mem_neighborFinset y w).1 hw) hn h

/-- Restore both actual owner stars. First restore y while x
remains deleted, then restore x in the original graph. -/
theorem restore (ex : G.Adj x s) (ey : G.Adj y s)
    (hxy : ¬ G.Adj x y) (m : Fin 7)
    (hm : T.col.Missing s m) (hmU : m ∉ T.U) (hmB : m ≠ T.b s) :
    HasKColouring G 7 := by
  classical
  let P := cubicStarCore G x
  have hPG : P ≤ G := fun _ _ h => h.1
  obtain ⟨ψ,hkeep,hy⟩ :=
    r74_restore_cubic_star (G := P) (P := P) (x := y) le_rfl T.col T.b
      (fun w e => T.b_missing w e.1)
      (fun v w ev ew hn => T.b_inj v w ev.1 ew.1 hn)
  let label (v : V) := if v = s then m else T.a v
  have hmiss (v : V) (ev : G.Adj x v) : ψ.Missing v (label v) := by
    intro w f hf
    have hvx : v ≠ x := ev.ne.symm
    have hvy : v ≠ y := fun h => hxy (h ▸ ev)
    by_cases hwy : w = y
    · subst w
      have he := (hy f.symm)
      have hc : ψ.colour f = T.b v := (ψ.symmetric f).trans he
      by_cases hvs : v = s
      · subst v
        exact hmB ((by simpa [label] using hf : ψ.colour f = m).symm.trans hc)
      · have h := T.compatible v ev f.1.symm hvs
        exact h ((by simpa [label,hvs] using hf : ψ.colour f = T.a v).symm.trans hc)
    · have h := hkeep f hvy hwy
      have hcore : (doubleStarCore G x y).Adj v w := ⟨f,hvy,hwy⟩
      by_cases hvs : v = s
      · subst v
        exact hm hcore (h.symm.trans (by simpa [label] using hf))
      · exact T.a_missing v ev hvs hcore (h.symm.trans (by simpa [label,hvs] using hf))
  have hinj (v w : V) (ev : G.Adj x v) (ew : G.Adj x w) (hn : v ≠ w) :
      label v ≠ label w := by
    intro he
    by_cases hvs : v = s
    · subst v
      have h := mem_image.mpr (show ∃ a ∈ (G.neighborFinset x).erase s, T.a a = m from
        ⟨w,mem_erase.mpr ⟨hn.symm,(G.mem_neighborFinset x w).2 ew⟩,by simpa [label,hn.symm] using he.symm⟩)
      exact hmU h
    · by_cases hws : w = s
      · subst w
        exact hmU (mem_image.mpr ⟨v,mem_erase.mpr ⟨hvs,(G.mem_neighborFinset x v).2 ev⟩,
          by simpa [label,hvs] using he⟩)
      · exact T.a_inj v w ev ew hvs hws hn (by simpa [label,hvs,hws] using he)
  obtain ⟨χ,_,_⟩ := r74_restore_cubic_star (G := G) (P := G) (x := x) le_rfl ψ label hmiss hinj
  exact ⟨χ⟩

end DoubleStarTable

theorem doubleStarCore_le_root (x y s : V) :
    doubleStarCore G x y ≤ FanRoot G s x := by
  intro v w e
  have h : cubicStarCore G x ≤ FanRoot G x s := cubicStarCore_le_root x s
  have h' := h e.1
  simpa only [FanRoot,Sym2.eq_swap (a := x) (b := s)] using h'

/-- Take the exact row labels from one actual root colouring,
not an independently chosen abstract palette. -/
theorem r78_doubleStar_table_from_root {s x y : V} (ex : G.Adj s x)
    (ey : G.Adj s y) (hxy : ¬ G.Adj x y) (hxs : x ≠ y)
    (hcrit : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G s x) 7)
    (f : (FanRoot G s x).Adj s y)
    (hc : φ.colour f ∈ commonPresent φ) :
    ∃ T : DoubleStarTable G x y s,
      T.b s = φ.colour f ∧ T.b s ∈ T.U ∧
      (∀ c, φ.Missing s c → c ∈ T.U ∧ T.col.Missing s c) := by
  classical
  let P := doubleStarCore G x y
  let hP : P ≤ FanRoot G s x := doubleStarCore_le_root x y s
  let a (v : V) : Fin 7 :=
    if h : G.Adj x v ∧ v ≠ s then φ.colour (fanRoot_adj_of_ne h.1.symm h.2 h.1.ne.symm).symm else 0
  have yedge (v : V) (h : G.Adj y v) : (FanRoot G s x).Adj y v :=
    fanRoot_adj_of_ne h ey.ne.symm hxs.symm
  let b (v : V) : Fin 7 :=
    if h : G.Adj y v then φ.colour (yedge v h) else 0
  have aeq (v : V) (h : G.Adj x v) (hn : v ≠ s) :
      a v = φ.colour (fanRoot_adj_of_ne h.symm hn h.ne.symm).symm := by simp [a,h,hn]
  have beq (v : V) (h : G.Adj y v) : b v = φ.colour (yedge v h) := by simp [b,h]
  let T : DoubleStarTable G x y s :=
    { col := φ.restrict hP
      a := a
      b := b
      a_missing := by
        intro v ev hn w ew he
        have l := (fanRoot_adj_of_ne ev.symm hn ev.ne.symm)
        have hne : w ≠ x := ew.1.2.2
        have h := φ.proper (hP ew) l hne
        apply h
        change φ.colour (hP ew) = a v at he
        rw [aeq v ev hn,φ.symmetric l.symm] at he
        exact he
      b_missing := by
        intro v ev w ew he
        have h := φ.proper (hP ew) (yedge v ev).symm ew.2.2
        apply h
        change φ.colour (hP ew) = b v at he
        rw [beq v ev,φ.symmetric (yedge v ev)] at he
        exact he
      a_inj := by
        intro v w ev ew hv hw hn he
        rw [aeq v ev hv,aeq w ew hw] at he
        exact φ.proper _ _ hn he
      b_inj := by
        intro v w ev ew hn he
        rw [beq v ev,beq w ew] at he
        exact φ.proper _ _ hn he
      compatible := by
        intro v ev ew hv he
        rw [aeq v ev hv,beq v ew] at he
        have l := fanRoot_adj_of_ne ev.symm hv ev.ne.symm
        exact φ.proper l (yedge v ew).symm hxs
          ((φ.symmetric l).trans (he.trans (φ.symmetric (yedge v ew)))) }
  have hb : T.b s = φ.colour f := by
    change b s = _
    rw [beq s ey.symm]
    exact φ.symmetric f.symm
  have presented (c : Fin 7) (hp : ¬ φ.Missing x c) : c ∈ T.U := by
    obtain ⟨v,l,hl⟩ := φ.exists_colour_of_not_missing hp
    have hv : v ≠ s := by
      intro h
      subst v
      exact (fanRoot_adj_iff.mp l).2 (by simp [Sym2.eq_swap])
    have ev := (fanRoot_adj_iff.mp l).1
    exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hv,(G.mem_neighborFinset x v).2 ev⟩,
      (aeq v ev hv).trans hl⟩
  refine ⟨T,hb,?_,?_⟩
  · rw [hb]
    exact presented _ (mem_filter.mp hc).2.2
  · intro c h
    exact ⟨presented c (fun hn => hcrit.no_seven_colour ⟨φ.restoreEdge c h hn⟩),fun _ l => h (hP l)⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.restore
#print axioms Main7A2.AuditSpecial.r78_doubleStar_table_from_root
