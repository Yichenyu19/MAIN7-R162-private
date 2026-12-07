import Main7A2.RootedDonorBound

open Main7 Finset

namespace Main7A2

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [Fintype I]

/-- A single physical donor and the distinct degree-two terminals it meets.
The first leg is chosen to have a parent adjacent to the donor. -/
structure DonorPairs (G : SimpleGraph V) [DecidableRel G.Adj] (d : V) (I : Type*) where
  terminal : I → V
  injective : Function.Injective terminal
  degree_two : ∀ i, G.degree (terminal i) = 2
  legs : ∀ i, TerminalLegs G (terminal i)
  sees_first : ∀ i, G.Adj d (legs i).first

namespace DonorPairs
variable {d : V} (A : DonorPairs G d I)

abbrev rootGraph (r : I) : SimpleGraph V :=
  FanRoot G (A.terminal r) (A.legs r).first

theorem terminal_ne_parent (hc : SevenCritical G) (i j : I) {w : V}
    (e : G.Adj (A.terminal j) w) : A.terminal i ≠ w := by
  have h := degree_two_parent_full hc (A.degree_two j) e.symm
  intro eq
  rw [← eq, A.degree_two] at h
  omega

theorem parents_ne_of_index_ne (hc : SevenCritical G) {i j : I}
    (hij : i ≠ j) {w z : V} (hw : G.Adj (A.terminal i) w)
    (hz : G.Adj (A.terminal j) z) : w ≠ z := by
  intro he
  subst z
  exact hij (A.injective (degree_two_unique_parent_terminal hc
    (A.degree_two i) (A.degree_two j) hw.symm hz.symm))

/-- At a nonroot terminal both actual legs survive the root edge deletion. -/
def rootLegs (hc : SevenCritical G) (r i : I) (hir : i ≠ r) :
    TerminalLegs (A.rootGraph r) (A.terminal i) where
  first := (A.legs i).first
  second := (A.legs i).second
  e₁ := fanRoot_adj_of_ne (A.legs i).e₁
    (fun h => hir (A.injective h)) (A.terminal_ne_parent hc i r (A.legs r).e₁)
  e₂ := fanRoot_adj_of_ne (A.legs i).e₂
    (fun h => hir (A.injective h)) (A.terminal_ne_parent hc i r (A.legs r).e₁)
  distinct := (A.legs i).distinct
  exhaustive w h := (A.legs i).exhaustive w (fanRoot_adj_iff.mp h).1

def Double (i : I) : Prop := G.Adj d (A.legs i).second

/-- Exact external first rule, at each physical root edge, for every actual
choice of the two incident nonroot legs. The graph and donor are fixed. -/
def RootCross : Prop :=
  ∀ (r i j : I) (hir : i ≠ r) (hjr : j ≠ r), i ≠ j →
    ∀ (U : TerminalLegs (A.rootGraph r) (A.terminal i))
      (W : TerminalLegs (A.rootGraph r) (A.terminal j)),
      G.Adj d U.first → G.Adj d W.first → CrossRule U W

/-- Exact external second rule, requiring the donor to see both root parents. -/
def RootKite : Prop :=
  ∀ (r i j : I), A.Double r → i ≠ r → j ≠ r → i ≠ j →
    ∀ (U : TerminalLegs (A.rootGraph r) (A.terminal i))
      (W : TerminalLegs (A.rootGraph r) (A.terminal j)),
      G.Adj d U.first → G.Adj d W.first → DoubleRootRule U W

theorem root_colourable (hc : SevenCritical G) (r : I) :
    HasKColouring (A.rootGraph r) 7 :=
  hc.edge_deletion_seven_colour (A.legs r).e₁

theorem terminal_card_le_four (hc : SevenCritical G) (cross : A.RootCross) :
    Fintype.card I ≤ 4 := by
  classical
  by_contra h
  have hpos : 0 < Fintype.card I := by omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hpos
  let S := (univ : Finset I).erase r
  let T := fun i : S => A.terminal i.val
  let L : ∀ i : S, TerminalLegs (A.rootGraph r) (T i) :=
    fun i => A.rootLegs hc r i.val (Finset.mem_erase.mp i.property).1
  obtain ⟨φ⟩ := A.root_colourable hc r
  have hbound := rooted_nonroot_card_le_three T
    (fun i j h => Subtype.ext (A.injective h)) L
    (fun i j hij => cross r i.val j.val
      (Finset.mem_erase.mp i.property).1 (Finset.mem_erase.mp j.property).1
      (fun h => hij (Subtype.ext h)) (L i) (L j)
      (A.sees_first i.val) (A.sees_first j.val)) φ
  have hcard : Fintype.card S = Fintype.card I - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  omega

private theorem exists_outside (S : Finset I) (h : S.card < Fintype.card I) :
    ∃ j : I, j ∉ S := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset I).card by simpa using h)
  exact ⟨j,hj⟩

/-- A double pair among four met terminals is excluded by rooting at a
different actual terminal. No colour table is shared between roots. -/
theorem no_double_of_four (hc : SevenCritical G) (cross : A.RootCross)
    (hcard : Fintype.card I = 4) (i : I) : ¬ A.Double i := by
  classical
  intro hi
  obtain ⟨r,hr⟩ := exists_outside ({i} : Finset I) (by simp [hcard])
  have hri : r ≠ i := by simpa using hr
  obtain ⟨j,hj⟩ := exists_outside ({i,r} : Finset I) (by simp [hcard,hri.symm])
  have hji : j ≠ i := fun h => hj (by simp [h])
  have hjr : j ≠ r := fun h => hj (by simp [h])
  obtain ⟨k,hk⟩ := exists_outside ({i,r,j} : Finset I) (by simp [hcard,hri.symm,hji.symm,hjr.symm])
  have hki : k ≠ i := fun h => hk (by simp [h])
  have hkr : k ≠ r := fun h => hk (by simp [h])
  have hkj : k ≠ j := fun h => hk (by simp [h])
  let U := A.rootLegs hc r i hri.symm
  let W := A.rootLegs hc r j hjr
  let Z := A.rootLegs hc r k hkr
  obtain ⟨φ⟩ := A.root_colourable hc r
  exact no_double_among_three_nonroot U W Z
    (fun h => hji (A.injective h).symm)
    (fun h => hki (A.injective h).symm)
    (fun h => hkj (A.injective h).symm)
    (cross r i j hri.symm hjr hji.symm U W (A.sees_first i) (A.sees_first j))
    (cross r i k hri.symm hkr hki.symm U Z (A.sees_first i) (A.sees_first k))
    (cross r j k hjr hkr hkj.symm W Z (A.sees_first j) (A.sees_first k))
    (cross r i j hri.symm hjr hji.symm U.flip W hi (A.sees_first j))
    (cross r i k hri.symm hkr hki.symm U.flip Z hi (A.sees_first k)) φ

/-- Three distinct double pairs are impossible, by rooting at one of them. -/
theorem not_three_double (hc : SevenCritical G) (cross : A.RootCross)
    (kite : A.RootKite) {r i j : I} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    (hr : A.Double r) (hi : A.Double i) (hj : A.Double j) : False := by
  let U := A.rootLegs hc r i hir
  let W := A.rootLegs hc r j hjr
  obtain ⟨φ⟩ := A.root_colourable hc r
  exact no_three_double_pairs U W
    (cross r i j hir hjr hij U W (A.sees_first i) (A.sees_first j))
    (cross r i j hir hjr hij U W.flip (A.sees_first i) hj)
    (cross r i j hir hjr hij U.flip W hi (A.sees_first j))
    (cross r i j hir hjr hij U.flip W.flip hi hj)
    (kite r i j hr hir hjr hij U W (A.sees_first i) (A.sees_first j))
    (kite r i j hr hir hjr hij U W.flip (A.sees_first i) hj) φ

noncomputable def doubleSet : Finset I := by
  classical
  exact univ.filter A.Double

@[simp] theorem mem_doubleSet (i : I) : i ∈ A.doubleSet ↔ A.Double i := by
  classical
  simp [doubleSet]

theorem double_card_le_two (hc : SevenCritical G) (cross : A.RootCross)
    (kite : A.RootKite) : A.doubleSet.card ≤ 2 := by
  classical
  by_contra h
  have hpos : 0 < A.doubleSet.card := by omega
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hpos
  have h1 : ({r} : Finset I).card < A.doubleSet.card := by simp; omega
  obtain ⟨i,hi,hin⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  have hir : i ≠ r := by simpa using hin
  have h2 : ({r,i} : Finset I).card < A.doubleSet.card := by simp [hir.symm]; omega
  obtain ⟨j,hj,hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  have hjr : j ≠ r := fun h => hjn (by simp [h])
  have hji : j ≠ i := fun h => hjn (by simp [h])
  exact A.not_three_double hc cross kite hir hjr hji.symm
    ((A.mem_doubleSet r).1 hr) ((A.mem_doubleSet i).1 hi) ((A.mem_doubleSet j).1 hj)

/-- These are actual distinct parent neighbours of the single fixed donor,
not copies of incidences or a multigraph. -/
noncomputable def parentHits : Finset V := by
  classical
  exact (univ.image fun i : I => (A.legs i).first) ∪
    (A.doubleSet.image fun i : I => (A.legs i).second)

theorem mem_parentHits (w : V) :
    w ∈ A.parentHits ↔ G.Adj d w ∧ ∃ i, G.Adj (A.terminal i) w := by
  classical
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨A.sees_first i,i,(A.legs i).e₁⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(A.mem_doubleSet i).1 hi,i,(A.legs i).e₂⟩
  · rintro ⟨hd,i,hi⟩
    rcases (A.legs i).exhaustive w hi with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,(A.mem_doubleSet i).2 hd,rfl⟩)

theorem parentHits_card (hc : SevenCritical G) :
    A.parentHits.card = Fintype.card I + A.doubleSet.card := by
  classical
  have f : Function.Injective (fun i : I => (A.legs i).first) := by
    intro i j he
    by_contra hn
    exact A.parents_ne_of_index_ne hc hn (A.legs i).e₁ (A.legs j).e₁ he
  have g : Function.Injective (fun i : I => (A.legs i).second) := by
    intro i j he
    by_contra hn
    exact A.parents_ne_of_index_ne hc hn (A.legs i).e₂ (A.legs j).e₂ he
  have dis : Disjoint (univ.image fun i : I => (A.legs i).first)
      (A.doubleSet.image fun i : I => (A.legs i).second) := by
    apply Finset.disjoint_left.mpr
    intro w hw hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz
    by_cases e : i = j
    · subst j
      exact (A.legs i).distinct (hi.trans hj.symm)
    · exact A.parents_ne_of_index_ne hc e (A.legs i).e₁ (A.legs j).e₂ (hi.trans hj.symm)
  unfold parentHits
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ f,
    Finset.card_image_of_injective _ g, Finset.card_univ]

/-- Unified actual-graph donor capacity, conditional only on the two external
colouring rules and the explicit enumeration of met physical terminals. -/
theorem physical_five_parent_bound (hc : SevenCritical G) (cross : A.RootCross)
    (kite : A.RootKite) :
    A.parentHits.card ≤ 5 ∧
    (A.parentHits.card = 5 → Fintype.card I = 3 ∧ A.doubleSet.card = 2) := by
  classical
  have ht := A.terminal_card_le_four hc cross
  have hthree := A.double_card_le_two hc cross kite
  have hd : A.doubleSet.card ≤ Fintype.card I := by
    simpa using (Finset.card_le_card (Finset.subset_univ A.doubleSet))
  have hfour (h : Fintype.card I = 4) : A.doubleSet.card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact A.no_double_of_four hc cross h i ((A.mem_doubleSet i).1 hi)
  rw [A.parentHits_card hc]
  exact donor_capacity_classification _ _ hd ht hfour (fun _ => hthree)

end DonorPairs
end Main7A2
