import Main7A2.R46CFourShaveTwoBad
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two genuine root migrations turn the first common arm into
a root arm; the six-colour projection forces the third arm colour. -/
theorem r46c_four_third_arm_forced (hc : SevenCritical G)
    {x y w u v z t s : V} (e : G.Adj x y)
    (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hw : G.degree w = 7) (hu : G.degree u = 7) (hv : G.degree v = 7)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxv : x ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hxz : x ≠ z) (hyz : y ≠ z) (hyt : y ≠ t) (hys : y ≠ s)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4) (hs : G.degree s ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (ha : φ.Missing x a) (hb : b ∈ commonPresent φ) (hcR : c ∈ commonPresent φ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (l : (FanRoot G x y).Adj y v) (n : (FanRoot G x y).Adj v s)
    (hf : φ.colour f = a) (hg : φ.colour g = b)
    (hj : φ.colour j = b) (hd : φ.colour d = c) (hl : φ.colour l = c)
    (hza : φ.Missing z a) :
    φ.colour n = a := by
  classical
  have huz : u ≠ z := by intro h; rw [← h,hu] at hz; omega
  have hvz : v ≠ z := by intro h; rw [← h,hv] at hz; omega
  have hut : u ≠ t := d.ne
  have hwt : w ≠ t := by intro h; rw [← h,hw] at ht; omega
  have hxs : x ≠ s := by intro h; rw [← h,hx] at hs; omega
  have hws : w ≠ s := by intro h; rw [← h,hw] at hs; omega
  have hus : u ≠ s := by intro h; rw [← h,hu] at hs; omega
  have hxt : x ≠ t := by intro h; rw [← h,hx] at ht; omega
  let e' := (fanRoot_adj_iff.mp f).1.symm
  let j' : (FanRoot G w y).Adj y u :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm hwu.symm j.ne.symm).symm
  let d' : (FanRoot G w y).Adj u t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp d).1 hwu.symm j.ne.symm
  let l' : (FanRoot G w y).Adj y v :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp l).1.symm hwv.symm l.ne.symm).symm
  let n' : (FanRoot G w y).Adj v s :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp n).1 hwv.symm l.ne.symm
  let f' : (FanRoot G w y).Adj y x :=
    (fanRoot_adj_of_ne e hxw e.ne).symm
  obtain ⟨ψ,hkeep,_,_,_,hfill,_,hwb,_⟩ :=
    quartic_arm_pivot φ e f g hxz.symm hyz.symm (hf.symm ▸ ha) (hf.symm ▸ hza)
  have hwb' : ψ.Missing w b := hg ▸ hwb
  have hj' := (hkeep j j' (quartic_pair_ne f.ne hyz)).trans hj
  have hd' := (hkeep d d' (quartic_pair_ne hwu.symm huz)).trans hd
  have hl' := (hkeep l l' (quartic_pair_ne f.ne hyz)).trans hl
  have hn' := hkeep n n' (quartic_pair_ne hwv.symm hvz)
  have hf' := (hfill f').trans hf
  obtain ⟨ρ,hkeep',_,_,_,hfill',hub⟩ :=
    quartic_move_root ψ e' j' (hj'.symm ▸ hwb')
  let e'' := (fanRoot_adj_iff.mp j).1.symm
  let j'' : (FanRoot G u y).Adj y w :=
    (fanRoot_adj_of_ne e' hwu e'.ne).symm
  let f'' : (FanRoot G u y).Adj y x :=
    (fanRoot_adj_of_ne e hxu e.ne).symm
  let d'' : (FanRoot G u y).Adj u t :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp d).1.symm d.ne.symm hyt.symm).symm
  let l'' : (FanRoot G u y).Adj y v :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp l).1.symm huv.symm l.ne.symm).symm
  let n'' : (FanRoot G u y).Adj v s :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp n).1 huv.symm l.ne.symm
  have hub' : ρ.Missing u b := hj' ▸ hub
  have hj'' := (hfill' j'').trans hj'
  have hf'' := (hkeep' f' f'').trans hf'
  have hd'' := (hkeep' d' d'').trans hd'
  have hl'' := (hkeep' l' l'').trans hl'
  have hn'' := (hkeep' n' n'').trans hn'
  have hua : ¬ ρ.Missing u a := by
    -- The full-root vacancy is unique, by the degree identity.
    intro h
    have hcount := ρ.degree_add_fanMissing e'' u
    simp only [hu,true_or,ite_true] at hcount
    have hsub : ({a,b}:Finset (Fin 7)) ⊆ ρ.retainedMissing univ u := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,h⟩
      · exact mem_filter.mpr ⟨mem_univ _,hub'⟩
    have hcard := card_le_card hsub
    rw [card_pair hab] at hcard
    omega
  have haR : a ∈ commonPresent ρ := mem_filter.mpr ⟨mem_univ _,hua,fun h => h f'' hf''⟩
  by_contra hn
  exact r46c_four_shave_two_bad hc e'' hu hy hwu.symm huv hwv (.inl rfl)
    hut hyt hys ht hs ρ haR j'' d'' l'' n''
    (hj''.symm ▸ hub') (hd''.trans_ne hac.symm) (hl''.trans_ne hac.symm) (hn''.trans_ne hn)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_four_third_arm_forced
