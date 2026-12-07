import Main7A2.BetaRootPhysical

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

theorem beta_neighbour_present {k : ℕ} {x y w : V} {β : Fin k}
    (T : AuditBetaPath.BetaTable G x y β) (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxw : x ≠ w) (e : (FanRoot G x y).Adj y w) :
    ¬ T.col.Missing w β := by
  intro hm
  let c := T.col.colour e
  have hc : c ≠ β := (T.missY β).2 rfl e
  let H := T.col.twoColour c β
  have hclosed {u v : V} (hu : u = y ∨ u = w) (h : H.Adj u v) :
      v = y ∨ v = w := by
    rcases hu with rfl | rfl
    · rcases h with ⟨f,hf | hf⟩
      · right
        by_contra hn
        exact T.col.proper f e hn hf
      · exact False.elim (((T.missY β).2 rfl) f hf)
    · rcases h with ⟨f,hf | hf⟩
      · left
        by_contra hn
        exact T.col.proper f e.symm hn (hf.trans (T.col.symmetric e))
      · exact False.elim (hm f hf)
  have hreach {v : V} (hv : Relation.ReflTransGen H.Adj y v) : v = y ∨ v = w := by
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ edge ih => exact hclosed ih edge
  exact (hreach ((H.reachable_iff_reflTransGen y x).1
    (AuditBetaPath.root_link T hG hc).symm)).elim hxy hxw

theorem beta_neighbour_no_missing {k : ℕ} {x y w : V} {β : Fin k}
    (T : AuditBetaPath.BetaTable G x y β) (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxw : x ≠ w) (e : (FanRoot G x y).Adj y w) :
    ∀ q, ¬ T.col.Missing w q := by
  intro q hq
  have hβ := beta_neighbour_present T hG hxy hxw e
  have hqβ : q ≠ β := fun he => hβ (he ▸ hq)
  obtain ⟨U,_,hm,_⟩ := AuditBetaPath.swap_away T hG hxy hxw.symm e.ne.symm
    hqβ (Or.inl ⟨hq,hβ⟩)
  exact beta_neighbour_present U hG hxy hxw e
    ((hm β).2 (by rw [Equiv.swap_apply_right]; exact hq))

theorem tight_root_neighbour_degree_eq {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y w : V} (hx : G.degree x = 2) (hy : G.degree y = k)
    (hxy : G.Adj x y) (eyw : G.Adj y w) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) k) : G.degree w = k := by
  classical
  let L := legsOfTwo G hx hxy
  obtain ⟨β,T,_⟩ := betaTable_of_root_degrees hG L hy φ
  have e : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have hm := beta_neighbour_no_missing T hG hxy.ne hxw e
  have hcount := T.col.degree_add_fanMissing hxy w
  rw [if_neg (fun h => h.elim hxw.symm eyw.ne.symm)] at hcount
  have hcard : (T.col.retainedMissing univ w).card = 0 := by
    by_contra hn
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (T.col.retainedMissing univ w).card by omega)
    exact hm q (Finset.mem_filter.mp hq).2
  omega

theorem donor_degree_seven_and_no_low_neighbour (hc : SevenCritical G)
    {d : V} (hd : d ∈ donorSet G) :
    G.degree d = 7 ∧ ∀ z, G.Adj d z → 6 ≤ G.degree z := by
  obtain ⟨hnT,hnP,a,ha,hda⟩ := (mem_donorSet G d).1 hd
  obtain ⟨x,hx,hxa⟩ := (mem_parentSet G a).1 ha
  have hay := degree_two_parent_full hc hx hxa.symm
  have hxd : x ≠ d := by
    intro he
    exact hnT ((mem_twoSet G d).2 (he ▸ hx))
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxa
  refine ⟨tight_root_neighbour_degree_eq hc.no_seven_colour hx hay hxa hda.symm hxd φ,?_⟩
  intro z hdz
  have hxz : x ≠ z := by
    intro he
    subst z
    exact hnP ((mem_parentSet G d).2 ⟨x,hx,hdz.symm⟩)
  by_cases he : a = z
  · rw [← he,hay]
    decide
  · have h := tight_root_path_degree_ge hc.no_seven_colour hx hay hxa hda.symm hdz hxd hxz he φ
    omega

end Main7A2
