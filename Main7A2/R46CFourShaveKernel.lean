import Main7A2.R46CGenericCubicTwoGood
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- In a retained uncolourable kernel, a retained edge at the
opposite root whose colour is missing at the first root is mandatory. -/
theorem r46c_forced_stem (hG : ¬ HasKColouring G k)
    {x y w : V} (e : G.Adj x y) (φ : ProperEdgeColouring (FanRoot G x y) k)
    (K : Finset (Fin k)) {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ φ.rootedRetention K) (hF : ¬ HasKColouring F K.card)
    (hroot : F.Adj x y) (f : (FanRoot G x y).Adj y w)
    (hf : φ.colour f ∈ K) (hm : φ.Missing x (φ.colour f)) :
    F.Adj y w := by
  classical
  by_contra hn
  let p : {c : Fin k // c ∈ K} ≃ Fin K.card :=
    Fintype.equivOfCardEq (by simp)
  have hret {a b : V} (h : (FanRoot F x y).Adj a b) :
      (φ.retainedGraph K).Adj a b := by
    rcases hFH (fanRoot_adj_iff.mp h).1 with hr | hr
    · exact hr
    · rw [SimpleGraph.adj_edge] at hr
      exact ((fanRoot_adj_iff.mp h).2 hr.1.symm).elim
  let col : EdgeColour (FanRoot F x y) K.card :=
    fun {_ _} h => p ⟨φ.colour (hret h).choose,(hret h).choose_spec⟩
  let ψ : ProperEdgeColouring (FanRoot F x y) K.card :=
    { colour := col
      symmetric := by
        intro a b h
        apply congrArg p
        apply Subtype.ext
        exact φ.symmetric (hret h).choose
      proper := by
        intro a b d h j hne eq
        exact φ.proper (hret h).choose (hret j).choose hne
          (congrArg Subtype.val (p.injective eq)) }
  let a := p ⟨φ.colour f,hf⟩
  have he {v w : V} (h : (FanRoot F x y).Adj v w) (hh : ψ.colour h = a) :
      φ.colour (hret h).choose = φ.colour f := by
    exact congrArg Subtype.val (p.injective hh)
  have hx : ψ.Missing x a := fun v h hh => hm (hret h).choose (he h hh)
  have hy : ψ.Missing y a := by
    intro v h hh
    by_cases hv : v = w
    · subst v
      exact hn (fanRoot_adj_iff.mp h).1
    · exact φ.proper (hret h).choose f hv (he h hh)
  exact hF ⟨ψ.restoreEdge a hx hy⟩

/-- A one-common-colour shave of a full--quartic root has
a genuine six-colour obstruction with the stated physical caps. -/
theorem r46c_four_shave_kernel (hG : ¬ HasKColouring G 7)
    (hcap : ∀ v, G.degree v ≤ 7) {x y : V}
    (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hc : c ∈ commonPresent φ) :
    let K := (univ : Finset (Fin 7)).erase c
    let H := φ.rootedRetention K
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      H.degree x = 6 ∧ H.degree y = 3 ∧
      (∀ v, H.degree v ≤ 6) := by
  classical
  dsimp only
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  have hk : K.card = 6 := by simp [K]
  have hmiss (v : V) (h : ¬ φ.Missing v c) :
      φ.retainedMissing K v = φ.retainedMissing univ v := by
    ext a
    simp only [retainedMissing,mem_filter,mem_univ,true_and]
    constructor
    · exact And.right
    · intro hm
      exact ⟨mem_erase.mpr ⟨fun he => h (he ▸ hm),mem_univ _⟩,hm⟩
  have hdX := φ.degree_rootedRetention_add_missing K e x
  have hdY := φ.degree_rootedRetention_add_missing K e y
  have hx' := φ.degree_add_fanMissing e x
  have hy' := φ.degree_add_fanMissing e y
  simp only [true_or,or_true,ite_true] at hdX hdY hx' hy'
  rw [hmiss x (mem_filter.mp hc).2.1] at hdX
  rw [hmiss y (mem_filter.mp hc).2.2] at hdY
  change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at hdX
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdY
  have hX : H.degree x = 6 := by omega
  have hY : H.degree y = 3 := by omega
  have hH (v : V) : H.degree v ≤ 6 := by
    by_cases hvx : v = x
    · rw [hvx,hX]
    by_cases hvy : v = y
    · rw [hvy,hY]; decide
    have h := φ.degree_rootedRetention_add_missing K e v
    simp only [hvx,hvy,or_self,ite_false,Nat.add_zero] at h
    change H.degree v + (φ.retainedMissing K v).card = K.card at h
    omega
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_edgeMinimalObstruction
    (retained_root_uncolourable hG e φ K) (retained_root_deleted_colourable φ K)
  exact ⟨F,hFH,hk ▸ hF,hroot,hX,hY,hH⟩

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.r46c_forced_stem
#print axioms Main7A2.AuditGeneralPalette.r46c_four_shave_kernel
