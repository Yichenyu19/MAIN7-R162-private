import Main7A2.TwoTerminalSaturation
import Main7A2.TwoPairMissingAssignment
import Main7A2.PhysicalChargeLedger

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The original vertices are retained; every actual terminal leg is removed. -/
def terminalCut : Set (Sym2 V) :=
  {e | ∃ u v : V, e = s(u,v) ∧ (u ∈ twoSet G ∨ v ∈ twoSet G)}

abbrev terminalCore := G.deleteEdges (terminalCut G)

theorem mem_terminalCut (u v : V) :
    s(u,v) ∈ terminalCut G ↔ u ∈ twoSet G ∨ v ∈ twoSet G := by
  constructor
  · rintro ⟨a,b,he,h⟩
    rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (a,b))).mp he with eq | eq
    · have hu : u = a := congrArg Prod.fst eq
      have hv : v = b := congrArg Prod.snd eq
      simpa only [hu,hv] using h
    · have hu : u = b := congrArg Prod.fst eq
      have hv : v = a := congrArg Prod.snd eq
      simpa only [hu,hv,or_comm] using h
  · intro h
    exact ⟨u,v,rfl,h⟩

theorem terminalCore_adj {u v : V} :
    (terminalCore G).Adj u v ↔ G.Adj u v ∧ u ∉ twoSet G ∧ v ∉ twoSet G := by
  rw [SimpleGraph.deleteEdges_adj, mem_terminalCut, not_or]

theorem terminalLegGraph_adj {u v : V} :
    (G.deleteEdges (terminalCut G)ᶜ).Adj u v ↔
      G.Adj u v ∧ (u ∈ twoSet G ∨ v ∈ twoSet G) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_compl_iff,not_not,mem_terminalCut]

theorem terminal_not_parent (hc : SevenCritical G) {u : V}
    (hu : u ∈ twoSet G) : u ∉ parentSet G := by
  intro h
  have h7 := parent_degree G hc h
  have h2 := (mem_twoSet G u).1 hu
  omega

theorem terminal_no_terminal_edge (hc : SevenCritical G) {u v : V}
    (hu : u ∈ twoSet G) (hv : v ∈ twoSet G) : ¬ G.Adj u v := by
  intro e
  exact terminal_not_parent G hc hv ((mem_parentSet G v).2
    ⟨u,(mem_twoSet G u).1 hu,e⟩)

theorem terminalCore_twin (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    {a b : V} (ha : a ∈ parentSet G) (hb : b ∈ parentSet G) :
    ∀ w, (terminalCore G).Adj a w ↔ (terminalCore G).Adj b w := by
  have hn (p : V) (hp : p ∈ parentSet G) : p ∉ twoSet G :=
    fun h => terminal_not_parent G hc h hp
  intro w
  rw [terminalCore_adj,terminalCore_adj]
  simp only [hn a ha, hn b hb, not_false_eq_true, true_and]
  rw [two_terminal_parent_neighbours G hc independent hT hcharge ha,
    two_terminal_parent_neighbours G hc independent hT hcharge hb]

theorem terminalCore_le_root {x a : V} (hx : x ∈ twoSet G) :
    terminalCore G ≤ FanRoot G x a := by
  intro v w e
  obtain ⟨e',hv,hw⟩ := (terminalCore_adj G).1 e
  apply fanRoot_adj_iff.mpr
  refine ⟨e',?_⟩
  intro he
  rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (x,a))).mp he with h | h
  · have he' : v = x := congrArg Prod.fst h
    exact hv (he'.symm ▸ hx)
  · have he' : w = x := congrArg Prod.snd h
    exact hw (he'.symm ▸ hx)

/-- All original terminal legs can be restored once a colour is
assigned to every parent, distinct across each actual terminal pair. -/
theorem restore_all_terminal_legs (hc : SevenCritical G)
    (φ : ProperEdgeColouring (terminalCore G) 7) (c : V → Fin 7)
    (hm : ∀ p ∈ parentSet G, φ.Missing p (c p))
    (hd : ∀ {x a b}, x ∈ twoSet G → G.Adj x a → G.Adj x b → a ≠ b → c a ≠ c b) :
    HasKColouring G 7 := by
  apply restore_terminal_stars φ (twoSet G : Set V) c
  · intro v w e
    obtain ⟨e',h⟩ := (terminalLegGraph_adj G).1 e
    rcases h with hv | hw
    · exact Or.inl ⟨hv,fun hw => terminal_no_terminal_edge G hc hv hw e'⟩
    · exact Or.inr ⟨fun hv => terminal_no_terminal_edge G hc hv hw e',hw⟩
  · intro v hv w e
    exact (terminalCore_adj G).1 e |>.2.1 hv
  · intro v w z hv e f
    obtain ⟨e',he⟩ := (terminalLegGraph_adj G).1 e
    obtain ⟨f',hf⟩ := (terminalLegGraph_adj G).1 f
    exact degree_two_unique_parent_terminal hc
      ((mem_twoSet G w).1 (he.resolve_left hv))
      ((mem_twoSet G z).1 (hf.resolve_left hv)) e' f'
  · intro v w z hv e f hne
    exact hd hv ((terminalLegGraph_adj G).1 e).1 ((terminalLegGraph_adj G).1 f).1 hne
  · intro v w hv e
    obtain ⟨e',he⟩ := (terminalLegGraph_adj G).1 e
    exact hm v ((mem_parentSet G v).2 ⟨w,(mem_twoSet G w).1 (he.resolve_left hv),e'.symm⟩)

end Main7A2
