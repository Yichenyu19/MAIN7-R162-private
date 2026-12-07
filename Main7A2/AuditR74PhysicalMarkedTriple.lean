import Main7A2.AuditR74RigidTripleOrbit
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual deletion of the star of x, keeping every other edge. -/
def cubicStarCore (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ≠ x ∧ w ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cubicStarCore_le_root (x a : V) : cubicStarCore G x ≤ FanRoot G x a := by
  intro v w h
  apply fanRoot_adj_iff.mpr
  refine ⟨h.1,?_⟩
  intro he
  rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (x,a))).mp he with he | he
  · exact h.2.1 (congrArg Prod.fst he)
  · exact h.2.2 (congrArg Prod.snd he)

/-- Extend a real star-deleted colouring to any physical subgraph
of G, using a prescribed missing label on each restored spoke. -/
theorem r74_restore_cubic_star {P : SimpleGraph V} {x : V} (hPG : P ≤ G)
    (φ : ProperEdgeColouring (cubicStarCore G x) 7) (label : V → Fin 7)
    (hm : ∀ w, P.Adj x w → φ.Missing w (label w))
    (hd : ∀ u v, P.Adj x u → P.Adj x v → u ≠ v → label u ≠ label v) :
    ∃ ψ : ProperEdgeColouring P 7,
      (∀ {v w : V} (e : P.Adj v w) (hv : v ≠ x) (hw : w ≠ x),
        ψ.colour e = φ.colour (show (cubicStarCore G x).Adj v w from ⟨hPG e,hv,hw⟩)) ∧
      (∀ {w : V} (e : P.Adj x w), ψ.colour e = label w) := by
  classical
  let colour : EdgeColour P 7 := fun {v w} e =>
    if hv : v = x then label w else
    if hw : w = x then label v else
    φ.colour (show (cubicStarCore G x).Adj v w from ⟨hPG e,hv,hw⟩)
  let ψ : ProperEdgeColouring P 7 := {
    colour := colour
    symmetric := by
      intro v w e
      by_cases hv : v = x
      · subst v
        simp [colour,e.ne.symm]
      · by_cases hw : w = x
        · subst w
          simp [colour,hv]
        · simpa [colour,hv,hw] using φ.symmetric (show (cubicStarCore G x).Adj v w from ⟨hPG e,hv,hw⟩)
    proper := by
      intro v w u e f hne
      by_cases hv : v = x
      · subst v
        simpa [colour] using hd w u e f hne
      · by_cases hw : w = x
        · subst w
          have hu : u ≠ x := hne.symm
          have h := hm v e.symm (show (cubicStarCore G x).Adj v u from ⟨hPG f,hv,hu⟩)
          simpa [colour,hv,hu] using h.symm
        · by_cases hu : u = x
          · subst u
            have h := hm v f.symm (show (cubicStarCore G x).Adj v w from ⟨hPG e,hv,hw⟩)
            simpa [colour,hv,hw] using h
          · simpa [colour,hv,hw,hu] using φ.proper
              (show (cubicStarCore G x).Adj v w from ⟨hPG e,hv,hw⟩)
              (show (cubicStarCore G x).Adj v u from ⟨hPG f,hv,hu⟩) hne }
  refine ⟨ψ,?_,?_⟩
  · intro v w e hv hw
    simp [ψ,colour,hv,hw]
  · intro w e
    simp [ψ,colour]

structure MarkedCubicStar (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) where
  support : Fin 3 → V
  tip : Fin 3 → V
  owner : Fin 3 → V
  inj : Function.Injective support
  dx : G.degree x = 3
  es : ∀ i, G.Adj x (support i)
  exhaust : ∀ v, G.Adj x v → ∃ i, support i = v
  ds : ∀ i, G.degree (support i) = 7
  dt : ∀ i, G.degree (tip i) = 6
  dOwner : ∀ i, G.degree (owner i) = 5
  et : ∀ i, G.Adj (support i) (tip i)
  eo : ∀ i, G.Adj (tip i) (owner i)

namespace MarkedCubicStar
variable {x : V} (S : MarkedCubicStar G x)
include S

theorem support_ne (i : Fin 3) : S.support i ≠ x := (S.es i).ne.symm
theorem tip_ne (i : Fin 3) : S.tip i ≠ x := by
  have h := S.dt i
  have hx := S.dx
  intro e
  rw [e] at h
  omega
theorem owner_ne (i : Fin 3) : S.owner i ≠ x := by
  have h := S.dOwner i
  have hx := S.dx
  intro e
  rw [e] at h
  omega
theorem tip_away (i j : Fin 3) : S.tip i ≠ S.support j := by
  have h := S.dt i
  have h' := S.ds j
  intro e
  rw [e] at h
  omega

def coreEdge (i : Fin 3) : (cubicStarCore G x).Adj (S.support i) (S.tip i) :=
  ⟨S.et i,S.support_ne i,S.tip_ne i⟩

theorem core_degree_support (i : Fin 3) : (cubicStarCore G x).degree (S.support i) = 6 := by
  classical
  have he : (cubicStarCore G x).neighborFinset (S.support i) =
      (G.neighborFinset (S.support i)).erase x := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,mem_erase]
    change (G.Adj (S.support i) w ∧ S.support i ≠ x ∧ w ≠ x) ↔ _
    have hn := S.support_ne i
    tauto
  have h := congrArg Finset.card he
  rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem
    ((G.mem_neighborFinset (S.support i) x).2 (S.es i).symm),
    SimpleGraph.card_neighborFinset_eq_degree,S.ds i] at h
  omega

theorem core_degree_tip (i : Fin 3) : (cubicStarCore G x).degree (S.tip i) = 6 := by
  classical
  have hn : ¬ G.Adj (S.tip i) x := by
    intro e
    obtain ⟨j,hj⟩ := S.exhaust _ e.symm
    exact S.tip_away i j hj.symm
  have he : (cubicStarCore G x).neighborFinset (S.tip i) =
      G.neighborFinset (S.tip i) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    change (G.Adj (S.tip i) w ∧ S.tip i ≠ x ∧ w ≠ x) ↔ _
    exact ⟨fun h => h.1,fun h => ⟨h,S.tip_ne i,fun e => hn (e ▸ h)⟩⟩
  have h := congrArg Finset.card he
  rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree,S.dt i] at h
  exact h

private theorem singleton_missing (φ : ProperEdgeColouring (cubicStarCore G x) 7)
    (v : V) (hv : (cubicStarCore G x).degree v = 6) :
    ∃ m, ∀ d, φ.Missing v d ↔ d = m := by
  classical
  have h := φ.degree_retained_add_missing univ v
  rw [φ.retainedGraph_univ,hv,card_univ,Fintype.card_fin] at h
  have hcard : (φ.retainedMissing univ v).card = 1 := by omega
  obtain ⟨m,hm⟩ := card_eq_one.mp hcard
  exact ⟨m,fun d => by
    have hh : d ∈ φ.retainedMissing univ v ↔ d = m := by rw [hm,mem_singleton]
    simpa [retainedMissing] using hh⟩

private theorem indices_cover {i j k l : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- Restore the two other spokes, with exact assigned colours,
to obtain the genuine root at support i. -/
theorem repeated_edge (hc : SevenCritical G)
    (φ : ProperEdgeColouring (cubicStarCore G x) 7)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : Fin 7} (hab : a ≠ b)
    (hi : φ.Missing (S.support i) a) (hj : φ.Missing (S.support j) a)
    (hk : φ.Missing (S.support k) b) : φ.colour (S.coreEdge i) = b := by
  classical
  let P := FanRoot G x (S.support i)
  let label (v : V) : Fin 7 := if v = S.support j then a else b
  have caseP (w : V) (e : P.Adj x w) : w = S.support j ∨ w = S.support k := by
    have ew := (fanRoot_adj_iff.mp e).1
    obtain ⟨l,hl⟩ := S.exhaust w ew
    have hli : l ≠ i := by
      intro h
      subst l
      exact (fanRoot_adj_iff.mp e).2 (by rw [← hl])
    rcases indices_cover S (l := l) hij hik hjk with h | h | h
    · exact False.elim (hli h)
    · exact .inl (hl.symm.trans (congrArg S.support h))
    · exact .inr (hl.symm.trans (congrArg S.support h))
  have hjk' : S.support j ≠ S.support k := S.inj.ne hjk
  obtain ⟨ψ,hkeep,hlabel⟩ := r74_restore_cubic_star
    (G := G) (P := P) (fun _ _ e => (fanRoot_adj_iff.mp e).1) φ label
    (fun w e => by
      rcases caseP w e with rfl | rfl
      · simpa [label] using hj
      · simpa [label,hjk'.symm] using hk)
    (fun u v e f hn => by
      rcases caseP u e with rfl | rfl <;> rcases caseP v f with rfl | rfl
      · exact False.elim (hn rfl)
      · simpa [label,hjk'.symm] using hab
      · simpa [label,hjk'.symm] using hab.symm
      · exact False.elim (hn rfl))
  have hi' : ψ.Missing (S.support i) a := by
    intro w e he
    have hnx : w ≠ x := by
      intro h
      subst w
      exact (fanRoot_adj_iff.mp e).2 (Sym2.eq_swap (a := S.support i) (b := x))
    exact hi (show (cubicStarCore G x).Adj (S.support i) w from
      ⟨(fanRoot_adj_iff.mp e).1,S.support_ne i,hnx⟩) ((hkeep e (S.support_ne i) hnx).symm.trans he)
  have ek : P.Adj x (S.support k) := by
    apply fanRoot_spoke_iff.mpr
    exact ⟨S.es k,S.inj.ne hik.symm⟩
  have hxB : ¬ ψ.Missing x b := fun h => h ek (by simpa [label,hjk'.symm] using hlabel ek)
  have hiB : ¬ ψ.Missing (S.support i) b := by
    intro h
    have hd := ψ.degree_add_fanMissing (S.es i) (S.support i)
    simp only [S.ds i,or_true,ite_true] at hd
    have hsub : ({a,b}:Finset (Fin 7)) ⊆ ψ.retainedMissing univ (S.support i) := by
      intro d hd'
      simp only [mem_insert,mem_singleton] at hd'
      rcases hd' with rfl | rfl
      · simp [retainedMissing,hi']
      · simp [retainedMissing,h]
    have hcard := card_le_card hsub
    rw [card_pair hab] at hcard
    omega
  have f : P.Adj (S.support i) (S.tip i) :=
    cubicStarCore_le_root x (S.support i) (S.coreEdge i)
  have g : P.Adj (S.tip i) (S.owner i) :=
    cubicStarCore_le_root x (S.support i) ⟨S.eo i,S.tip_ne i,S.owner_ne i⟩
  have hrig := r74_marked_six_stem_rigid hc (S.es i) S.dx (S.ds i) (S.dt i)
    (S.dOwner i) ψ b hxB hiB f g
  exact (hkeep f (S.support_ne i) (S.tip_ne i)).symm.trans hrig

/-- Discharge the abstract triple's restoration interface
in the physical marked cubic star. -/
theorem impossible (hc : SevenCritical G) : False := by
  classical
  let H := cubicStarCore G x
  let R : RigidTriple H := {
    support := S.support
    tip := S.tip
    inj := S.inj
    tip_away := S.tip_away
    edge := S.coreEdge
    missing_support := fun φ i => singleton_missing S φ _ (S.core_degree_support i)
    missing_tip := fun φ i => singleton_missing S φ _ (S.core_degree_tip i)
    no_distinct := by
      intro φ i j k hij hik hjk a b c hi hj hk hab hac hbc
      let label (v : V) : Fin 7 := if v = S.support i then a else if v = S.support j then b else c
      have hsi : S.support i ≠ S.support j := S.inj.ne hij
      have hsk : S.support i ≠ S.support k := S.inj.ne hik
      have hjk' : S.support j ≠ S.support k := S.inj.ne hjk
      have cases (v : V) (e : G.Adj x v) : v = S.support i ∨ v = S.support j ∨ v = S.support k := by
        obtain ⟨l,hl⟩ := S.exhaust v e
        rcases indices_cover S (l := l) hij hik hjk with h | h | h
        · exact .inl (hl.symm.trans (congrArg S.support h))
        · exact .inr (.inl (hl.symm.trans (congrArg S.support h)))
        · exact .inr (.inr (hl.symm.trans (congrArg S.support h)))
      obtain ⟨ψ,_,_⟩ := r74_restore_cubic_star (G := G) (P := G) le_rfl φ label
        (fun v e => by
          rcases cases v e with rfl | rfl | rfl
          · simpa [label] using hi
          · simpa [label,hsi.symm] using hj
          · simpa [label,hsk.symm,hjk'.symm] using hk)
        (fun u v e f hn => by
          rcases cases u e with rfl | rfl | rfl <;> rcases cases v f with rfl | rfl | rfl
          all_goals first
            | exact False.elim (hn rfl)
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hab
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hab.symm
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hac
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hac.symm
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hbc
            | simpa [label,hsi.symm,hsk.symm,hjk'.symm] using hbc.symm)
      exact hc.no_seven_colour ⟨ψ⟩
    repeated := by
      intro φ i j k hij hik hjk a b hab hi hj hk
      exact ⟨S.repeated_edge hc φ hij hik hjk hab hi hj hk,
        S.repeated_edge hc φ hij.symm hjk hik hab hj hi hk⟩ }
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour (S.es 0)
  exact R.impossible (φ.restrict (cubicStarCore_le_root x (S.support 0)))

end MarkedCubicStar
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r74_restore_cubic_star
#print axioms Main7A2.AuditSpecial.MarkedCubicStar.repeated_edge
#print axioms Main7A2.AuditSpecial.MarkedCubicStar.impossible
