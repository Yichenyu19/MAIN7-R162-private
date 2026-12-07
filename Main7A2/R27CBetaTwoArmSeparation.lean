import Main7A2.R27CBetaTwoArmLink

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {P : SimpleGraph V} {k : ℕ}

/-- Two distinct missing-alpha vertices linked in an actual two-colour
graph exclude every other missing-alpha vertex from their component,
including vertices missing both colours. -/
theorem linked_missing_excludes_third (φ : ProperEdgeColouring P k)
    {a b : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : φ.Missing u a) (hv : φ.Missing v a) (hw : φ.Missing w a)
    (hl : (φ.twoColour a b).Reachable u v) :
    ¬ (φ.twoColour a b).Reachable u w := by
  intro hr
  have hbu : ¬ φ.Missing u b := fun hm =>
    huv.symm (NearOrbit.isolated_of_two_missing φ hu hm hl)
  have hbv : ¬ φ.Missing v b := fun hm =>
    huv (NearOrbit.isolated_of_two_missing φ hv hm hl.symm)
  have hbw : ¬ φ.Missing w b := fun hm =>
    huw (NearOrbit.isolated_of_two_missing φ hw hm hr.symm)
  exact φ.three_kempe_ends_separate huv huw hvw
    (NearOrbit.endpoint_of_missing_present φ hu hbu)
    (NearOrbit.endpoint_of_missing_present φ hv hbv)
    (NearOrbit.endpoint_of_missing_present φ hw hbw) hl hr

variable {G : SimpleGraph V} {x y u s t r z : V} {β : Fin k}

/-- In the single-stem cut, the normalized first arm separates the
donor from the root-side vertex and the other remote leg. -/
theorem beta_two_arm_cut_separation (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hut : u ≠ t)
    (hyr : y ≠ r) (huz : u ≠ z) (htz : t ≠ z)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s) (g : (FanRoot G x y).Adj s t)
    (j : (FanRoot G x y).Adj u r) (l : (FanRoot G x y).Adj r z)
    (hf : T.col.colour f = β)
    (hg : T.col.colour l = T.col.colour g)
    (hta : T.col.Missing t (T.col.colour e)) (htb : T.col.Missing t β)
    (hza : T.col.Missing z (T.col.colour e))
    (hγβ : T.col.colour g ≠ β) :
    let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=r) (t:=z))
    ¬ (ρ.twoColour (T.col.colour e) (T.col.colour g)).Reachable u y ∧
      ¬ (ρ.twoColour (T.col.colour e) (T.col.colour g)).Reachable u r := by
  let H := stemCut G x y u
  let ρ := T.col.restrict (stemCut_le (G:=G) (x:=x) (y:=y) (u:=u))
  let α := T.col.colour e
  let γ := T.col.colour g
  have ht := beta_arm_terminal_side T hG hxy hxu hxs hxt hys hyt hut
    e f g hf hta htb hγβ
  have huα : ρ.Missing u α := by
    change ρ.Missing u (T.col.colour e)
    rw [T.col.symmetric e]
    exact missing_of_restrict_cut T.col stemCut_le e.symm
      (fun h => (fanRoot_adj_iff.mp h).2 (Sym2.eq_swap (a:=u) (b:=y)))
  have hyα : ρ.Missing y α := missing_of_restrict_cut T.col stemCut_le e
    (fun h => (fanRoot_adj_iff.mp h).2 rfl)
  have htα : ρ.Missing t α := fun _ h => hta (stemCut_le h)
  have hzα : ρ.Missing z α := fun _ h => hza (stemCut_le h)
  have hy' := linked_missing_excludes_third ρ hut e.ne.symm hyt.symm huα htα hyα ht
  have hz' := linked_missing_excludes_third ρ hut huz htz huα htα hzα ht
  have l' : H.Adj r z := fanRoot_adj_of_ne l hyr.symm j.ne.symm
  have hsub : armCut G x y u r z ≤ H :=
    fun _ _ h => (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp h).1).1
  have hle := twoColour_restrict_le ρ hsub α γ
  refine ⟨fun h => hy' (reach_mono_actual hle h),?_⟩
  intro h
  apply hz'
  exact (reach_mono_actual hle h).trans (show (ρ.twoColour α γ).Adj r z
    from ⟨l',Or.inr hg⟩).reachable

end Main7A2
#print axioms Main7A2.linked_missing_excludes_third
#print axioms Main7A2.beta_two_arm_cut_separation
