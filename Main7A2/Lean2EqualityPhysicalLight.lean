import Main7.DeliveryBridgeD5
import Main7A2.Lean2EqualityTwoTwoCore

open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean2Equality.Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Definitionally identical to the A2 degree layer and full row. -/
def layer (G : SimpleGraph V) [DecidableRel G.Adj] (d : Nat) : Finset V :=
  univ.filter (fun v => G.degree v=d)
def fullRow (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun q => G.degree q=6)
theorem mem_layer (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (d : Nat) :
    v∈layer G d ↔ G.degree v=d := by simp [layer]

/-- Exact interfaces of existing physical local results, explicitly
passed to isolate this checked terminal from historical cache gaps. -/
def FourFivePrivacy (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b q z, G.degree a=4 → G.degree b=5 → G.Adj b a →
    (fullRow G a).card=3 → q∈fullRow G a → G.Adj q z →
    G.degree z≤4 → z≠a →
    ∀ p∈(fullRow G a).erase q, ∀ w, G.Adj p w → G.degree w≤4 → w=a

def PairPrivacy (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b q z, G.degree a=4 → G.degree b=4 → G.Adj b a →
    G.degree q=6 → G.Adj a q → G.Adj q z → G.degree z≤4 → z=a ∨ z=b

def SharedCubicNoTriangle (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y z w, G.degree x=3 → G.degree y=6 → G.degree z=3 →
    G.degree w=6 → x≠z → G.Adj x y → G.Adj y z → G.Adj y w →
    G.Adj z w → False

/-- The physical equality shape needed from R1, with no assumption
about the number of vertices or the number of cubic owners. -/
def QuarticAllShared (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a, G.degree a=4 →
    (fullRow G a).card=3 ∧
    ∀ q∈fullRow G a, ∃ z, G.Adj q z ∧ G.degree z≤4 ∧ z≠a

/-- The unique non-full neighbour of an equality quartic must be
a quartic, by the previously proved physical 4--5 root lemma. -/
theorem quartic_all_shared_partner (hc : SixCritical G) (hE : EdgeMinimalObstruction G 6)
    (h45 : FourFivePrivacy G)
    (hs : QuarticAllShared G) {a : V} (ha : G.degree a=4) :
    ∃ b, G.Adj a b ∧ G.degree b=4 ∧
      ∀ c, G.Adj a c → G.degree c≠6 → c=b := by
  classical
  obtain ⟨hrow,hshared⟩ := hs a ha
  let N := G.neighborFinset a
  let R := fullRow G a
  have hN : N.card=4 := by rw [G.card_neighborFinset_eq_degree,ha]
  have hR : R.card=3 := hrow
  have hsub : R⊆N := filter_subset _ _
  have hd : (N\R).card=1 := by rw [card_sdiff_of_subset hsub,hN,hR]
  obtain ⟨b,hb⟩ := card_eq_one.mp hd
  have hbm : b∈N\R := by rw [hb]; simp
  have e : G.Adj a b := (G.mem_neighborFinset a b).1 (mem_sdiff.mp hbm).1
  have hb6 : G.degree b≠6 := fun h => (mem_sdiff.mp hbm).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hbm).1,h⟩)
  have hsum := hE.adj_degree_sum_ge e
  have hcap := hc.degree_le_six b
  have hb4 : G.degree b=4 := by
    by_contra hne
    have hb5 : G.degree b=5 := by omega
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<R.card by omega)
    obtain ⟨z,ez,hz,hza⟩ := hshared q hq
    have hrest : (R.erase q).card=2 := by rw [card_erase_of_mem hq,hR]
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<(R.erase q).card by omega)
    obtain ⟨w,ew,hw,hwa⟩ := hshared p (mem_erase.mp hp).2
    exact hwa (h45 a b q z ha hb5 e.symm hrow hq
      ez hz hza p hp w ew hw)
  refine ⟨b,e,hb4,?_⟩
  intro c ec hc6
  have hm : c∈N\R := mem_sdiff.mpr
    ⟨(G.mem_neighborFinset a c).2 ec,fun h => hc6 (mem_filter.mp h).2⟩
  rw [hb] at hm
  exact mem_singleton.mp hm

theorem quartic_all_shared_even (hc : SixCritical G) (hE : EdgeMinimalObstruction G 6)
    (h45 : FourFivePrivacy G) (hs : QuarticAllShared G) :
    (layer G 4).card%2=0 := by
  apply Main7A2.Collab.R1Equality.symmetric_unique_partner_even (layer G 4) G.Adj
    (fun _ _ e => e.symm) (fun a e => e.ne rfl)
  intro a ha
  obtain ⟨b,e,hb,hu⟩ := quartic_all_shared_partner hc hE h45 hs ((mem_layer G a 4).1 ha)
  exact ⟨b,(mem_layer G b 4).2 hb,e,fun c hc' ec => hu c ec
    (by have := (mem_layer G c 4).1 hc'; omega)⟩

/-- Two equality quartics that are adjacent are twins on the full
layer, and their shared supports cannot have any cubic owner. -/
theorem quartic_all_shared_twins (hpair : PairPrivacy G) (hs : QuarticAllShared G)
    {a b : V} (ha : G.degree a=4) (hb : G.degree b=4) (e : G.Adj a b) :
    fullRow G a=fullRow G b ∧
    ∀ q∈fullRow G a, ∀ z, G.Adj q z → G.degree z≤4 → z=a ∨ z=b := by
  have ha' := hs a ha
  have hb' := hs b hb
  have hpriv (q : V) (hq : q∈fullRow G a) (z : V) (ez : G.Adj q z) (hz : G.degree z≤4) :
      z=a ∨ z=b :=
    hpair a b q z ha hb e.symm (mem_filter.mp hq).2
      ((G.mem_neighborFinset a q).1 (mem_filter.mp hq).1) ez hz
  have hsub : fullRow G a⊆fullRow G b := by
    intro q hq
    obtain ⟨z,ez,hz,hza⟩ := ha'.2 q hq
    have he := (hpriv q hq z ez hz).resolve_left hza
    subst z
    exact mem_filter.mpr ⟨(G.mem_neighborFinset b q).2 ez.symm,(mem_filter.mp hq).2⟩
  exact ⟨Main7A2.Collab.R1Equality.paired_shared_rows_eq _ _ ha'.1 hb'.1 hsub,hpriv⟩

private theorem lean2_fullRow_mem {a q : V} :
    q ∈ fullRow G a ↔ G.Adj a q ∧ G.degree q=6 := by
  simp [fullRow]

private theorem lean2_fullRow_sub (a : V) :
    fullRow G a ⊆ layer G 6 :=
  fun q hq => (mem_layer G q 6).2 (lean2_fullRow_mem.mp hq).2

/-- The equality (2,2) profile is impossible without a finite search.
Two cubic rows share a support, whose four full neighbours must all
lie in the three common full supports of the adjacent quartic pair. -/
theorem lean2_equality_two_two_impossible (hc : SixCritical G) (hE : EdgeMinimalObstruction G 6)
    (h45 : FourFivePrivacy G) (hpair : PairPrivacy G) (htri : SharedCubicNoTriangle G)
    (hloose : ∀ a, G.degree a=3 → (fullRow G a).card=3)
    (hcover0 : ∀ q, G.degree q=6 → ∃ a, G.Adj q a ∧ (G.degree a=3 ∨ G.degree a=4))
    (h3 : (layer G 3).card=2)
    (h4 : (layer G 4).card=2)
    (h6 : (layer G 6).card=8)
    (hs : QuarticAllShared G) : False := by
  classical
  let Q := layer G 6
  obtain ⟨x,z,hxz,hxzD⟩ := card_eq_two.mp h3
  have hx : G.degree x=3 := (mem_layer G x 3).1 (by rw [hxzD]; simp)
  have hz : G.degree z=3 := (mem_layer G z 3).1 (by rw [hxzD]; simp)
  obtain ⟨a,haD⟩ := card_pos.mp (show 0<(layer G 4).card by omega)
  have ha := (mem_layer G a 4).1 haD
  obtain ⟨b,eab,hb,_⟩ := quartic_all_shared_partner hc hE h45 hs ha
  have hab := eab.ne
  have habD : ({a,b}:Finset V)=layer G 4 := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with h|h
      · subst v; exact haD
      · have h' := mem_singleton.mp h
        subst v; exact (mem_layer G b 4).2 hb
    · simp [hab,h4]
  obtain ⟨htwins,hpriv⟩ := quartic_all_shared_twins hpair hs ha hb eab
  let X := fullRow G x
  let Z := fullRow G z
  let A := fullRow G a
  have hX : X.card=3 := hloose x hx
  have hZ : Z.card=3 := hloose z hz
  have hA : A.card=3 := (hs a ha).1
  have hdis (v : V) (hv : G.degree v=3) :
      Disjoint (fullRow G v) A := by
    apply disjoint_left.mpr
    intro w hw hwA
    have h := hpriv w hwA (v) (lean2_fullRow_mem.mp hw).1.symm (by omega)
    rcases h with h|h
    · rw [h,ha] at hv; omega
    · rw [h,hb] at hv; omega
  obtain ⟨y,hy⟩ := Main7A2.Lean2Equality.two_cubic_rows_intersect Q X Z A
    h6 hX hZ hA (lean2_fullRow_sub x) (lean2_fullRow_sub z)
    (lean2_fullRow_sub a) (hdis x hx) (hdis z hz)
  obtain ⟨hyX,hyZ⟩ := mem_inter.mp hy
  have hxy := (lean2_fullRow_mem.mp hyX).1
  have hzy := (lean2_fullRow_mem.mp hyZ).1
  have hy6 := (lean2_fullRow_mem.mp hyX).2
  let R := fullRow G y
  have hR : 4≤R.card := by
    have hv := hE.vizing_adjacency hc.degree_le_six hxy.symm
    have hsub : (G.neighborFinset y).filter
        (fun w => G.degree w=6 ∧ w≠x) ⊆ R :=
      fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
    have hh := card_le_card hsub
    change 7≤G.degree x+((G.neighborFinset y).filter
      (fun w => G.degree w=6 ∧ w≠x)).card at hv
    omega
  have hcover : Q⊆X∪Z∪A := by
    intro w hw
    have hw6 := (mem_layer G w 6).1 hw
    obtain ⟨v,ev,hv⟩ := hcover0 w hw6
    have hr : w∈fullRow G v := lean2_fullRow_mem.mpr ⟨ev.symm,hw6⟩
    rcases hv with hv3|hv4
    · have hvD := (mem_layer G v 3).2 hv3
      rw [hxzD] at hvD
      rcases mem_insert.mp hvD with h|h
      · subst v; exact mem_union_left _ (mem_union_left _ hr)
      · have hh := mem_singleton.mp h
        subst v; exact mem_union_left _ (mem_union_right _ hr)
    · have hvD := (mem_layer G v 4).2 hv4
      rw [←habD] at hvD
      rcases mem_insert.mp hvD with h|h
      · subst v; exact mem_union_right _ hr
      · have hh := mem_singleton.mp h
        subst v
        apply mem_union_right
        change w∈fullRow G a
        rw [htwins]
        exact hr
  have hRX : Disjoint R X := by
    apply disjoint_left.mpr
    intro w hw hXw
    exact htri z y x w hz hy6 hx (lean2_fullRow_mem.mp hw).2
      hxz.symm hzy hxy.symm (lean2_fullRow_mem.mp hw).1
      (lean2_fullRow_mem.mp hXw).1
  have hRZ : Disjoint R Z := by
    apply disjoint_left.mpr
    intro w hw hZw
    exact htri x y z w hx hy6 hz (lean2_fullRow_mem.mp hw).2
      hxz hxy hzy.symm (lean2_fullRow_mem.mp hw).1
      (lean2_fullRow_mem.mp hZw).1
  exact Main7A2.Lean2Equality.two_cubic_pair_capacity_impossible Q X Z A R
    hA hR (lean2_fullRow_sub y) hcover hRX hRZ

/-- Unified physical equality terminal, conditional only on the
explicit already-targeted local adjacency/receipt shape interfaces. -/
theorem four_low_shape_terminal (hc : SixCritical G) (hE : EdgeMinimalObstruction G 6)
    (h45 : FourFivePrivacy G) (hpair : PairPrivacy G) (htri : SharedCubicNoTriangle G)
    (hloose : ∀ a, G.degree a=3 → (fullRow G a).card=3)
    (hcover0 : ∀ q, G.degree q=6 → ∃ a, G.Adj q a ∧ (G.degree a=3 ∨ G.degree a=4))
    (hs : QuarticAllShared G)
    (h3 : 0<(layer G 3).card)
    (hlow : (layer G 3).card+(layer G 4).card=4)
    (h6 : (layer G 6).card=2*(layer G 3).card+(layer G 4).card+2)
    (hpure : (layer G 3).card=4 → (layer G 4).card=0 → False) : False := by
  have heven := quartic_all_shared_even hc hE h45 hs
  apply Main7A2.Lean2Equality.four_low_terminal _ _ h3 hlow heven
  · intro ha hb
    exact lean2_equality_two_two_impossible hc hE h45 hpair htri hloose hcover0 ha hb
      (by omega) hs
  · exact hpure

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.quartic_all_shared_partner
#print axioms Main7A2.Lean2Equality.Physical.quartic_all_shared_even
#print axioms Main7A2.Lean2Equality.Physical.quartic_all_shared_twins
#print axioms Main7A2.Lean2Equality.Physical.lean2_equality_two_two_impossible
#print axioms Main7A2.Lean2Equality.Physical.four_low_shape_terminal
