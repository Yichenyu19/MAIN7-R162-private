import Main7A2.TightPureCContract
import Main7A2.AuditSpecialSmallCharge

open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditReceiver
namespace Main7A2.NearOrbit
variable {V : Type*} {P : SimpleGraph V} {k : ℕ}

/-- A component whose actual colour slots are filled internally cannot
reach an external vertex. This does not assume that the tracked graph
is the whole two-colour component. -/
theorem colour_slots_closed (φ : ProperEdgeColouring P k) (a b : Fin k)
    (S : Set V)
    (slots : ∀ u ∈ S, ∀ c, c = a ∨ c = b →
      φ.Missing u c ∨ ∃ v ∈ S, ∃ e : P.Adj u v, φ.colour e = c)
    {u v : V} (hu : u ∈ S) (e : (φ.twoColour a b).Adj u v) : v ∈ S := by
  obtain ⟨f,hf⟩ := e
  rcases slots u hu (φ.colour f) hf with hm | ⟨w,hw,g,hg⟩
  · exact False.elim (hm f rfl)
  · have h : v = w := by
      by_contra hn
      exact φ.proper f g hn hg.symm
    exact h.symm ▸ hw

theorem reachable_of_closed_slots (φ : ProperEdgeColouring P k) (a b : Fin k)
    (S : Set V)
    (slots : ∀ u ∈ S, ∀ c, c = a ∨ c = b →
      φ.Missing u c ∨ ∃ v ∈ S, ∃ e : P.Adj u v, φ.colour e = c)
    {u v : V} (hu : u ∈ S) (e : (φ.twoColour a b).Reachable u v) : v ∈ S := by
  have h : Relation.ReflTransGen (φ.twoColour a b).Adj u v :=
    ((φ.twoColour a b).reachable_iff_reflTransGen u v).1 e
  clear e
  induction h with
  | refl => exact hu
  | tail _ e ih => exact colour_slots_closed φ a b S slots ih e

theorem isolated_of_two_missing (φ : ProperEdgeColouring P k) {a b : Fin k}
    {u v : V} (ha : φ.Missing u a) (hb : φ.Missing u b)
    (e : (φ.twoColour a b).Reachable u v) : v = u := by
  have h := reachable_of_closed_slots φ a b ({u} : Set V) (by
    intro w hw c hc
    have he : w = u := hw
    subst w
    rcases hc with rfl | rfl
    · exact Or.inl ha
    · exact Or.inl hb) (show u ∈ ({u} : Set V) from rfl) e
  exact h

theorem endpoint_of_missing_present (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,Or.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

theorem endpoint_of_present_missing (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,Or.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)
  · exact (hb f hf).elim

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact root palettes, with no hypothesis on any remote path colour. -/
theorem near_root_palettes (hc : SevenCritical G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ b g : Fin 7, b ≠ g ∧
      (∀ c, φ.Missing y c ↔ c = b) ∧
      (∀ c, φ.Missing x c ↔ c ≠ b ∧ c ≠ g) := by
  classical
  obtain ⟨g,hgx,hgy⟩ := exists_shared_colour hc hxy hx hy φ
  have hcard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmb := (mem_filter.mp hb).2
  have hby : ∀ c, φ.Missing y c ↔ c = b := by
    intro c
    refine ⟨fun h => ?_,fun h => h.symm ▸ hmb⟩
    apply Finset.card_le_one.mp (show (φ.retainedMissing univ y).card ≤ 1 by omega) c _ b hb
    simp [retainedMissing,h]
  have hbx : ¬ φ.Missing x b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b h hmb⟩
  refine ⟨b,g,fun h => hgy (h ▸ hmb),hby,?_⟩
  intro c
  constructor
  · intro h
    exact ⟨fun e => hbx (e ▸ h),fun e => hgx (e ▸ h)⟩
  · rintro ⟨hcb,hcg⟩
    exact (root_coverage hc hxy hx hy φ g hgx hgy c hcg).resolve_right
      (fun h => hcb ((hby c).1 h))

/-- A common missing colour of two distinct remote vertices can
become the full root's missing colour while both remote stars stay
unchanged. This is the root-swap analogue of the finite orbit. -/
theorem promote_common_missing (hc : SevenCritical G) {x y z t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a : Fin 7}
    (hza : φ.Missing z a) (hta : φ.Missing t a) (hxa : φ.Missing x a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ψ.Missing y a ∧
      (∀ c, ψ.Missing z c ↔ φ.Missing z c) ∧
      (∀ c, ψ.Missing t c ↔ φ.Missing t c) ∧
      (∀ v (e : (FanRoot G x y).Adj z v), ψ.colour e = φ.colour e) ∧
      (∀ v (e : (FanRoot G x y).Adj t v), ψ.colour e = φ.colour e) := by
  classical
  obtain ⟨b,g,hbg,hyb,hxg⟩ := near_root_palettes hc hxy hx hy φ
  have hmb := (hyb b).2 rfl
  have hxb : ¬ φ.Missing x b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b h hmb⟩
  have hya : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hxa h⟩
  have hl := φ.reachable_missing_of_uncolourable hc.no_seven_colour a b hxa hmb
  have sep {u : V} (hux : u ≠ x) (huy : u ≠ y) (hm : φ.Missing u a) :
      ¬ (φ.twoColour a b).Reachable x u := by
    by_cases hb : φ.Missing u b
    · intro h
      exact hux (isolated_of_two_missing φ hm hb h.symm).symm
    · exact φ.three_kempe_ends_separate hxy.ne hux.symm huy.symm
        (endpoint_of_missing_present φ hxa hxb) (endpoint_of_present_missing φ hya hmb)
        (endpoint_of_missing_present φ hm hb) hl
  have hzout := sep hzx hzy hza
  have htout := sep htx hty hta
  let ψ := φ.kempeSwap a b x
  exact ⟨ψ,(φ.missing_kempeSwap a b a x y hl).2 (by rw [Equiv.swap_apply_left]; exact hmb),
    fun c => φ.missing_kempeSwap_of_not_reachable a b c x z hzout,
    fun c => φ.missing_kempeSwap_of_not_reachable a b c x t htout,
    fun _ e => φ.kempeSwap_colour_of_not_reachable a b e hzout,
    fun _ e => φ.kempeSwap_colour_of_not_reachable a b e htout⟩

end Main7A2.NearOrbit
