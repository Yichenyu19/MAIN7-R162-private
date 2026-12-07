import Main7A2.AuditR103StrongRootLock
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
open LockedBoundary PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem z_ne_h : z ≠ h := by
  intro he
  have hd := P.dz
  rw [he,P.root.dh] at hd
  omega

theorem u_ne_h : u ≠ h := by
  intro he
  have hd := P.du
  rw [he,P.root.dh] at hd
  omega

def flip : ResidualArms G h y x q w v z u where
  root :=
    { edge := P.root.eh.symm
      dx := P.root.dh
      dy := P.root.dy
      dh := P.root.dx
      eh := P.root.edge.symm
      hx := P.root.hx.symm
      dq := P.root.dq
      eq := P.root.eq
      qx := P.hq_ne.symm
      arms := fun a ea hah hax haq => by
        obtain ⟨ha,b,hbx,hby,eb,hb⟩ := P.root.arms a ea hax hah haq
        have hbh : b ≠ h := by
          intro he
          rw [he,P.root.dh] at hb
          omega
        exact ⟨ha,b,hbh,hby,eb,hb⟩ }
  hwx := P.hwh
  hvx := P.hvh
  hwh := P.hwx
  hvh := P.hvx
  hwq := P.hwq
  hvq := P.hvq
  hwv := P.hwv
  ew := P.ew
  ev := P.ev
  ez := P.ez
  eu := P.eu
  hzx := P.z_ne_h
  hzy := P.hzy
  hux := P.u_ne_h
  huy := P.huy
  dz := P.dz
  du := P.du

theorem flip_core : P.flip.core = P.core := by
  ext a
  simp only [core,mem_insert,mem_singleton]
  tauto

theorem two_edge_retained (hc : SevenCritical G)
    {s t : V} (ht : t ∉ P.core)
    (l : (FanRoot G x y).Adj y s) (j : (FanRoot G x y).Adj t s) : G.degree t = 7 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ y
  let T : BoundaryTable (FanRoot G x y) P.core y A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨c,hc',hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  exact P.outside_degree hc φ ht (locked_tight_path_no_missing T (P.root_separation hc)
    (by simp [core]) ht l j (b₁ := b) (b₂ := c) (by simp [A,hb]) (by simp [A,hc'])
    (fun he => hn (by simp [he])))

theorem three_edge_retained (hc : SevenCritical G)
    {s t r : V} (hr : r ∉ P.core)
    (l₁ : (FanRoot G x y).Adj y s) (l₂ : (FanRoot G x y).Adj s t)
    (l₃ : (FanRoot G x y).Adj r t) : 6 ≤ G.degree r := by
  classical
  by_contra hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ y
  let T : BoundaryTable (FanRoot G x y) P.core y A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hrR := P.outside_roots hr
  have hVac := remote_missing_card P.root.edge hrR.1 hrR.2 φ
  exact locked_three_edge_no_two_missing T (P.root_separation hc) (by simp [core]) hr hA l₁ l₂ l₃
    (by change 2 ≤ (φ.retainedMissing univ r).card; omega)


/-- Both root choices cover all two-edge paths not returning to the
centre. Intermediate vertices need not be exterior. -/
theorem two_edge_full_all (hc : SevenCritical G)
    {s t : V} (ht : t ∉ P.core)
    (e : G.Adj y s) (f : G.Adj s t) : G.degree t = 7 := by
  classical
  by_cases hs : s = x
  · subst s
    have ht' : t ∉ P.flip.core := by rw [P.flip_core]; exact ht
    exact P.flip.two_edge_retained hc ht'
      ((fanRoot_adj_of_ne e.symm P.root.hx.symm e.ne.symm).symm)
      (fanRoot_adj_of_ne f P.root.hx.symm e.ne.symm).symm
  · exact P.two_edge_retained hc ht
      ((fanRoot_adj_of_ne e.symm hs e.ne.symm).symm)
      (fanRoot_adj_of_ne f hs e.ne.symm).symm

/-- In a simple three-edge path, only its first edge can be a
deleted root edge. Choosing the other root covers that case. -/
theorem three_edge_ge_six_all (hc : SevenCritical G)
    {s t r : V} (hr : r ∉ P.core) (hty : t ≠ y)
    (e : G.Adj y s) (f : G.Adj s t) (g : G.Adj t r) : 6 ≤ G.degree r := by
  classical
  by_cases hs : s = x
  · subst s
    have hr' : r ∉ P.flip.core := by rw [P.flip_core]; exact hr
    have hrR := P.flip.outside_roots hr'
    exact P.flip.three_edge_retained hc hr'
      ((fanRoot_adj_of_ne e.symm P.root.hx.symm e.ne.symm).symm)
      (fanRoot_adj_of_ne f P.root.hx.symm e.ne.symm)
      (fanRoot_adj_of_ne g.symm hrR.1 hrR.2)
  · have hrR := P.outside_roots hr
    exact P.three_edge_retained hc hr
      ((fanRoot_adj_of_ne e.symm hs e.ne.symm).symm)
      (fanRoot_adj_of_ne f hs e.ne.symm)
      (fanRoot_adj_of_ne g.symm hrR.1 hrR.2)

/-- A third strong support would contradict the R99 saturated
three-strong theorem. -/
theorem third_no_strong (hc : SevenCritical G)
    {s : V} (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s ≤ 4)
    (e : G.Adj q s) : False := by
  let R : TripleStrongRoot G x y h :=
    { edge := P.root.edge
      dx := P.root.dx
      dy := P.root.dy
      dh := P.root.dh
      eh := P.root.eh
      hx := P.root.hx
      arms := fun a ea hax hah => by
        by_cases haq : a = q
        · subst a
          exact ⟨P.root.dq,s,hsx,hsy,e,hs⟩
        · exact P.root.arms a ea hax hah haq }
  exact R.impossible hc

theorem third_private (hc : SevenCritical G) : lowHits G q = {y} := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  obtain ⟨hz,hu,_,_⟩ := P.partition hc φ
  ext s
  constructor
  · intro hs
    obtain ⟨e,hd⟩ := (mem_lowHits G q s).1 hs
    by_contra hn
    have hsy : s ≠ y := fun he => hn (mem_singleton.mpr he)
    have hsx : s ≠ x := by
      intro he
      rw [he,P.root.dx] at hd
      omega
    have hsh : s ≠ h := by
      intro he
      rw [he,P.root.dh] at hd
      omega
    by_cases hsz : s = z
    · subst s
      exact P.third_no_strong hc P.hzx P.hzy (by omega) e
    by_cases hsu : s = u
    · subst s
      exact P.third_no_strong hc P.hux P.huy (by omega) e
    have hsR : s ∉ P.core := by simp [core,hsx,hsy,hsh,hsz,hsu]
    have hfull := P.two_edge_full_all hc hsR P.root.eq e
    omega
  · intro hs
    have he := mem_singleton.mp hs
    subst s
    exact (mem_lowHits G q y).2 ⟨P.root.eq.symm,by rw [P.root.dy]⟩

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.flip_core
#print axioms Main7A2.AuditSpecial.ResidualArms.two_edge_full_all
#print axioms Main7A2.AuditSpecial.ResidualArms.three_edge_ge_six_all
#print axioms Main7A2.AuditSpecial.ResidualArms.third_private
