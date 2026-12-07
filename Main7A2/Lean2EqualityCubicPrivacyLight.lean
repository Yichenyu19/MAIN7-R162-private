import Main7A2.Lean2EqualityFinalLight
/-! Existing LMZ cubic privacy proof, migrated without changing its
mathematics to the verified light import chain. No legacy source edited.
Only all-loose cubics are needed for the equality closure. -/
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
open Main7A2.AuditTight
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
/-- A retained noncommon cubic stem may be rerooted; the very
same common colour is then forced on its second low leg. -/
theorem six_cubic_migrated_low_colour (hc : SixCritical G)
    {x y u t : V} (e : G.Adj x y) (dx : G.degree x = 3) (dy : G.degree y = 6)
    (du : G.degree u = 6) (dt : G.degree t ≤ 4)
    (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) (γ : Fin 6)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (l : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u t)
    (hb : φ.Missing y (φ.colour l)) : φ.colour j = γ := by
  classical
  have exu := (fanRoot_adj_iff.mp l).1
  have hux : u ≠ x := l.ne.symm
  have huy : u ≠ y := (fanRoot_spoke_iff.mp l).2
  obtain ⟨ψ,hm,hfill⟩ := φ.exists_fanMove e l hb
  have hp : ¬ ψ.Missing x γ := fun h => hpx ((hm.missing_centre γ).1 h)
  have hγ : φ.colour l ≠ γ := fun h => hpy (h ▸ hb)
  have hu : ¬ ψ.Missing u γ := by
    intro hn
    have hβ : ψ.Missing u (φ.colour l) := by
      intro v f hf
      have h : (FanRoot G x y).Adj u v :=
        fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1 hux huy
      have hvx : v ≠ x := by intro he; subst v; exact (fanRoot_spoke_iff.mp f.symm).2 rfl
      exact φ.proper h l.symm hvx ((hm.colour_kept h f).symm.trans (hf.trans (φ.symmetric l)))
    have hcard := ψ.degree_add_fanMissing exu u
    simp only [du,or_true,ite_true] at hcard
    have hsub : ({γ,φ.colour l}:Finset (Fin 6)) ⊆ ψ.retainedMissing univ u := by
      intro a ha
      rcases mem_insert.mp ha with h | h
      · exact mem_filter.mpr ⟨mem_univ _,h.symm ▸ hn⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp h).symm ▸ hβ⟩
    have hle := card_le_card hsub
    rw [card_pair hγ.symm] at hle
    omega
  have j' : (FanRoot G x u).Adj u t :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm htx j.ne.symm).symm
  exact (hm.colour_kept j j').symm.trans
    (six_cubic_second_low_colour hc exu dx du dt htx ψ γ hp hu j')


/-- A forced common-coloured physical leg creates an endpoint lock
to the cubic for every vacancy in the cubic's missing palette.
The force premise is instantiated below by actual rooted shaves. -/
theorem six_cubic_forced_leg_lock (hc : SixCritical G)
    {x y v z : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) {b r m : Fin 6}
    (hb : φ.Missing y b) (hrx : ¬ φ.Missing x r) (hry : ¬ φ.Missing y r)
    (hm : φ.Missing x m) (hmz : φ.Missing z m)
    (j : (FanRoot G x y).Adj v z)
    (force : ∀ ψ : ProperEdgeColouring (FanRoot G x y) 6,
      ψ.Missing y b → ¬ ψ.Missing x r → ¬ ψ.Missing y r →
      (∀ w (f : (FanRoot G x y).Adj x w), ψ.colour f=φ.colour f) →
      ψ.colour j=r) :
    (φ.twoColour r m).Reachable z x := by
  classical
  by_contra hn
  let ψ := φ.kempeSwap r m z
  have hrm : r≠m := fun h => hrx (h.symm ▸ hm)
  have hbm : b≠m := fun h => hc.no_six_colour ⟨φ.restoreEdge m hm (h ▸ hb)⟩
  have hbr : b≠r := fun h => hry (h ▸ hb)
  have hmy : ¬ φ.Missing y m := fun h => hc.no_six_colour ⟨φ.restoreEdge m hm h⟩
  have hb' : ψ.Missing y b := missing_swap_fixed_colour φ r m b z y hbr hbm hb
  have hrx' : ¬ ψ.Missing x r := fun h => hrx ((φ.missing_kempeSwap_of_not_reachable r m r z x hn).1 h)
  have hry' : ¬ ψ.Missing y r := by
    intro h
    by_cases hy : (φ.twoColour r m).Reachable z y
    · have hh := (φ.missing_kempeSwap r m r z y hy).1 h
      rw [Equiv.swap_apply_left] at hh
      exact hmy hh
    · exact hry ((φ.missing_kempeSwap_of_not_reachable r m r z y hy).1 h)
  have hj := force φ hb hrx hry (fun _ _ => rfl)
  have hreach : (φ.twoColour r m).Reachable z v :=
    (show (φ.twoColour r m).Adj z v from ⟨j.symm,.inl ((φ.symmetric j.symm).trans hj)⟩).reachable
  have hj' := φ.kempeSwap_colour_of_reachable r m j hreach
  rw [hj,Equiv.swap_apply_left] at hj'
  exact hrm ( (force ψ hb' hrx' hry' (fun _ f => φ.kempeSwap_colour_of_not_reachable r m f hn)).symm.trans hj')

theorem six_cubic_bad_pair_no_shared_missing (hc : SixCritical G)
    {x y u s t : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (du : G.degree u=6) (ds : G.degree s≤4) (dt : G.degree t≤4)
    (hsx : s≠x) (htx : t≠x) (hty : t≠y)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) {b r m : Fin 6}
    (hb : φ.Missing y b) (hrx : ¬ φ.Missing x r) (hry : ¬ φ.Missing y r)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj x u)
    (j : (FanRoot G x y).Adj u t) (hf : φ.colour f=b)
    (hm : φ.Missing x m) (hms : φ.Missing s m) (hmt : φ.Missing t m) : False := by
  classical
  have hl := six_cubic_second_low_colour hc e dx dy ds hsx φ r hrx hry l
  have hj := six_cubic_migrated_low_colour hc e dx dy du dt htx hty φ r hrx hry f j (hf.symm ▸ hb)
  have hst : s≠t := by
    intro h
    subst t
    exact φ.proper l.symm j.symm (fanRoot_spoke_iff.mp f).2.symm
      ((φ.symmetric l.symm).trans (hl.trans (hj.symm.trans (φ.symmetric j))))
  have hlinkS := six_cubic_forced_leg_lock hc e dx dy φ hb hrx hry hm hms l
    (fun ψ _ hx' hy' _ => six_cubic_second_low_colour hc e dx dy ds hsx ψ r hx' hy' l)
  have hlinkT := six_cubic_forced_leg_lock hc e dx dy φ hb hrx hry hm hmt j
    (fun ψ hb' hx' hy' hs' => six_cubic_migrated_low_colour hc e dx dy du dt htx hty ψ r hx' hy' f j
      (((hs' u f).trans hf).symm ▸ hb'))
  have hps : ¬ φ.Missing s r := fun h => h l.symm ((φ.symmetric l.symm).trans hl)
  have hpt : ¬ φ.Missing t r := fun h => h j.symm ((φ.symmetric j.symm).trans hj)
  exact φ.three_kempe_ends_separate hsx.symm htx.symm hst
    (NearOrbit.endpoint_of_present_missing φ hrx hm)
    (NearOrbit.endpoint_of_present_missing φ hps hms)
    (NearOrbit.endpoint_of_present_missing φ hpt hmt) hlinkS.symm hlinkT.symm


theorem six_edge_ne_of_left_ne {v w y s : V} (hvy : v≠y) (hvs : v≠s) :
    s(v,w) ≠ s(y,s) := by
  intro h
  rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (y,s))).mp h with h|h
  · exact hvy (congrArg Prod.fst h)
  · exact hvs (congrArg Prod.fst h)

/-- Prepare a true root table in which the full root and its second
low neighbour miss the same colour, and the prescribed other cubic
stem is coloured by that vacancy. -/
theorem six_cubic_normalize_bad_pair (hc : SixCritical G)
    {x y u s : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (ds : G.degree s≤4) (hsx : s≠x)
    (φ : ProperEdgeColouring (FanRoot G x y) 6)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj x u) :
    ∃ (ψ : ProperEdgeColouring (FanRoot G x y) 6) (b r : Fin 6),
      ψ.Missing y b ∧ ψ.Missing s b ∧
      ¬ ψ.Missing x r ∧ ¬ ψ.Missing y r ∧ ψ.colour f=b := by
  classical
  obtain ⟨b,r,hbr,hy,hx⟩ := six_cubic_palette hc e dx dy φ
  have hb := (hy b).2 rfl
  have hrx : ¬ φ.Missing x r := fun h => ((hx r).1 h).2 rfl
  have hry : ¬ φ.Missing y r := fun h => hbr ((hy r).1 h).symm
  have hprep : ∃ χ : ProperEdgeColouring (FanRoot G x y) 6,
      χ.Missing y b ∧ χ.Missing s b ∧ ¬ χ.Missing x r ∧ ¬ χ.Missing y r := by
    by_cases hbs : φ.Missing s b
    · exact ⟨φ,hb,hbs,hrx,hry⟩
    have hs := φ.degree_add_fanMissing e s
    simp only [hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hs
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(φ.retainedMissing univ s).card by omega)
    have has := (mem_filter.mp ha).2
    have hab : a≠b := fun h => hbs (h ▸ has)
    have har : a≠r := by
      intro h
      exact has l.symm ((φ.symmetric l.symm).trans ((six_cubic_second_low_colour hc e dx dy ds hsx φ r hrx hry l).trans h.symm))
    have hax := (hx a).2 ⟨hab,har⟩
    obtain ⟨χ,hx',hy',_,_,_,_,hbs'⟩ := r46c_generic_exterior_swap hc.no_six_colour e hsx l.ne.symm φ hax hb (.inl has)
    exact ⟨χ,(hy' b).2 hb,hbs'.2 has,fun h => hrx ((hx' r).1 h),fun h => hry ((hy' r).1 h)⟩
  obtain ⟨χ,hby,hbs,hrx,hry⟩ := hprep
  have ⟨hbr,hy,hx⟩ := six_cubic_palette_of hc e dx dy χ hby hrx hry
  by_cases hfb : χ.colour f=b
  · exact ⟨χ,b,r,hby,hbs,hrx,hry,hfb⟩
  have hfr : χ.colour f=r := by
    by_contra h
    exact ((hx _).2 ⟨hfb,h⟩) f rfl
  have hl := six_cubic_second_low_colour hc e dx dy ds hsx χ r hrx hry l
  obtain ⟨ψ,hcol,hkeep,_,hmy,hms⟩ := r46c_generic_recolour χ l hby hbs
  have hstar (v : V) (g : (FanRoot G x y).Adj x v) : ψ.colour g=χ.colour g :=
    hkeep g (six_edge_ne_of_left_ne e.ne hsx.symm)
  have hxb : ¬ ψ.Missing x b := by
    intro h
    have hχ : ¬ χ.Missing x b := fun h => hc.no_six_colour ⟨χ.restoreEdge b h hby⟩
    obtain ⟨v,g,hg⟩ := χ.exists_colour_of_not_missing hχ
    exact h g ((hstar v g).trans hg)
  exact ⟨ψ,r,b,hl ▸ hmy,hl ▸ hms,hxb,fun h => h l hcol,(hstar u f).trans hfr⟩


/-- LMZ Lemma 2.3 terminal: two distinct full supports of one cubic
cannot both have an additional low neighbour. Actual recolouring
and protected Kempe exchanges, no density hypothesis. -/
theorem six_cubic_two_bad_table_impossible (hc : SixCritical G)
    {x y u s t : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (du : G.degree u=6) (ds : G.degree s≤4) (dt : G.degree t≤4)
    (hsx : s≠x) (htx : t≠x) (hty : t≠y)
    (φ₀ : ProperEdgeColouring (FanRoot G x y) 6)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj x u)
    (j : (FanRoot G x y).Adj u t) : False := by
  classical
  obtain ⟨φ,b,r,hby,hbs,hrx,hry,hf⟩ := six_cubic_normalize_bad_pair hc e dx dy ds hsx φ₀ l f
  obtain ⟨hbr,hy,hx⟩ := six_cubic_palette_of hc e dx dy φ hby hrx hry
  have hl := six_cubic_second_low_colour hc e dx dy ds hsx φ r hrx hry l
  have hj := six_cubic_migrated_low_colour hc e dx dy du dt htx hty φ r hrx hry f j (hf.symm ▸ hby)
  have hsr : ¬ φ.Missing s r := fun h => h l.symm ((φ.symmetric l.symm).trans hl)
  have htr : ¬ φ.Missing t r := fun h => h j.symm ((φ.symmetric j.symm).trans hj)
  have hsc := φ.degree_add_fanMissing e s
  simp only [hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hsc
  have htc := φ.degree_add_fanMissing e t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at htc
  obtain ⟨a,ha,hab'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 6)).card<(φ.retainedMissing univ s).card by simp; omega)
  obtain ⟨k,hk,hkb'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 6)).card<(φ.retainedMissing univ t).card by simp; omega)
  have has := (mem_filter.mp ha).2
  have hkt := (mem_filter.mp hk).2
  have hab : a≠b := fun h => hab' (by simp [h])
  have hkb : k≠b := fun h => hkb' (by simp [h])
  have har : a≠r := fun h => hsr (h ▸ has)
  have hkr : k≠r := fun h => htr (h ▸ hkt)
  have hax := (hx a).2 ⟨hab,har⟩
  have hkx := (hx k).2 ⟨hkb,hkr⟩
  have hak : a≠k := by
    intro h
    exact six_cubic_bad_pair_no_shared_missing hc e dx dy du ds dt hsx htx hty
      φ hby hrx hry l f j hf hax has (h.symm ▸ hkt)
  have huy : u≠y := (fanRoot_spoke_iff.mp f).2
  have hus : u≠s := by intro h; rw [h] at du; omega

  -- Recolour the second low leg at y; the old common colour
  -- becomes a vacancy at the full root.
  obtain ⟨χ,hχl,hkeep,hmiss,hχy,hχs⟩ := r46c_generic_recolour φ l hby hbs
  have hχyr : χ.Missing y r := hl ▸ hχy
  have hχax : χ.Missing x a := hmiss (.inl hab) hax
  have hχkx : χ.Missing x k := hmiss (.inl hkb) hkx
  have hχas : χ.Missing s a := hmiss (.inl hab) has
  have hχkt : χ.Missing t k := hmiss (.inl hkb) hkt
  have hχf : χ.colour f=b := (hkeep f (six_edge_ne_of_left_ne e.ne hsx.symm)).trans hf
  have hχj : χ.colour j=r := (hkeep j (six_edge_ne_of_left_ne huy hus)).trans hj
  have hχrx : ¬ χ.Missing x r := by
    intro h
    obtain ⟨v,g,hg⟩ := φ.exists_colour_of_not_missing hrx
    exact h g ((hkeep g (six_edge_ne_of_left_ne e.ne hsx.symm)).trans hg)
  have hχky : ¬ χ.Missing y k := fun h => hc.no_six_colour ⟨χ.restoreEdge k hχkx h⟩
  have hχrt : ¬ χ.Missing t r := fun h => h j.symm ((χ.symmetric j.symm).trans hχj)

  -- The root-linked exchange moves the missing colour from k
  -- at x to k at y. The other low end is a separated endpoint.
  have hxy := χ.reachable_missing_of_uncolourable hc.no_six_colour k r hχkx hχyr
  have hxt : ¬ (χ.twoColour k r).Reachable x t :=
    χ.three_kempe_ends_separate e.ne htx.symm hty.symm
      (NearOrbit.endpoint_of_missing_present χ hχkx hχrx)
      (NearOrbit.endpoint_of_present_missing χ hχky hχyr)
      (NearOrbit.endpoint_of_missing_present χ hχkt hχrt) hxy
  let ξ := χ.kempeSwap k r x
  have hξky : ξ.Missing y k := (χ.missing_kempeSwap k r k x y hxy).2 (by
    rw [Equiv.swap_apply_left]; exact hχyr)
  have hξkx : ¬ ξ.Missing x k := by
    intro h
    have hh := (χ.missing_kempeSwap k r k x x SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hχrx hh
  have hξax := missing_swap_fixed_colour χ k r a x x hak har hχax
  have hξas := missing_swap_fixed_colour χ k r a x s hak har hχas
  have hξf : ξ.colour f=b := by
    rw [show ξ.colour f=Equiv.swap k r (χ.colour f) from
      χ.kempeSwap_colour_of_reachable k r f SimpleGraph.Reachable.rfl,hχf,
      Equiv.swap_apply_of_ne_of_ne hkb.symm hbr]
  have hξl : ξ.colour l=b := by
    rw [show ξ.colour l=Equiv.swap k r (χ.colour l) from
      χ.kempeSwap_colour_of_reachable k r l hxy,hχl,Equiv.swap_apply_of_ne_of_ne hkb.symm hbr]
  have hξj : ξ.colour j=r :=
    (ξ.symmetric j).trans ((χ.kempeSwap_colour_of_not_reachable k r j.symm hxt).trans
      ((χ.symmetric j.symm).trans hχj))

  -- An exterior protected exchange puts k at the vacancy of s.
  obtain ⟨ζ,hzx,hzy,_,hzkeep,_,_,hzks⟩ := r46c_generic_exterior_swap
    hc.no_six_colour e hsx l.ne.symm ξ hξax hξky (.inl hξas)
  have hζky := (hzy k).2 hξky
  have hζks := hzks.2 hξas
  have hζkx : ¬ ζ.Missing x k := fun h => hξkx ((hzx k).1 h)
  have hζf : ζ.colour f=b := (hzkeep f (by rw [hξf]; exact hab.symm)
    (by rw [hξf]; exact hkb.symm)).trans hξf
  have hζl : ζ.colour l=b := (hzkeep l (by rw [hξl]; exact hab.symm)
    (by rw [hξl]; exact hkb.symm)).trans hξl
  have hζj : ζ.colour j=r := (hzkeep j (by rw [hξj]; exact har.symm)
    (by rw [hξj]; exact hkr.symm)).trans hξj

  -- Recolour the same physical leg again. The root common colour
  -- is now k, but the other low leg still has r.
  obtain ⟨η,hηl,hηkeep,_,hηy,_⟩ := r46c_generic_recolour ζ l hζky hζks
  have hηb : η.Missing y b := hζl ▸ hηy
  have hηkx : ¬ η.Missing x k := by
    intro h
    obtain ⟨v,g,hg⟩ := ζ.exists_colour_of_not_missing hζkx
    exact h g ((hηkeep g (six_edge_ne_of_left_ne e.ne hsx.symm)).trans hg)
  have hηky : ¬ η.Missing y k := fun h => h l hηl
  have hηf : η.colour f=b := (hηkeep f (six_edge_ne_of_left_ne e.ne hsx.symm)).trans hζf
  have hηj : η.colour j=r := (hηkeep j (six_edge_ne_of_left_ne huy hus)).trans hζj
  have hfinal := six_cubic_migrated_low_colour hc e dx dy du dt htx hty η k hηkx hηky f j (hηf.symm ▸ hηb)
  exact hkr (hfinal.symm.trans hηj)

/-- Physical form of the terminal, without a given root colouring. -/
theorem six_cubic_two_bad_supports (hc : SixCritical G)
    {x y u s t : V} (dx : G.degree x=3) (dy : G.degree y=6)
    (du : G.degree u=6) (ds : G.degree s≤4) (dt : G.degree t≤4)
    (e : G.Adj x y) (f : G.Adj x u) (huy : u≠y)
    (l : G.Adj y s) (j : G.Adj u t) (hsx : s≠x) (htx : t≠x) : False := by
  classical
  have hty : t≠y := by intro h; rw [h,dy] at dt; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  exact six_cubic_two_bad_table_impossible hc e dx dy du ds dt hsx htx hty φ
    (fanRoot_adj_of_ne l.symm hsx l.ne.symm).symm
    (fanRoot_spoke_iff.mpr ⟨f,huy⟩)
    (fanRoot_adj_of_ne j.symm htx hty).symm


end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.six_cubic_two_bad_supports
