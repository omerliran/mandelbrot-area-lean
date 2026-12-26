module

public import MandelbrotArea.StationaryTravel
public import MandelbrotArea.StationaryMarks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tracks and limiting marks

Every limiting mark occurs as the limit of a returning orbit label.
Compactness supplies the corresponding limiting slope. Separation of
the centers gives eventual uniqueness of the labels, hence uniqueness
of that slope.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
  {j k : ι → ℕ} {a b d : ℂ}

/-- The limiting translation of a track is a limiting mark. -/
public theorem Track.mem (t : Track A (U : Filter ι) k a b) : a ∈ E A U := by
  refine ⟨fun i ↦ (A i).G (k i) 0,Eventually.of_forall fun i ↦ ?_,t.start⟩
  exact ⟨_,Nat.mod_lt _ (A i).pos,((A i).G_zero (k i)).symm⟩

/-- Turn an absolute mark index into a time measured from the chart center. -/
private lemma time (S : Focus) {x : ℂ} (hx : x ∈ S.Z) :
    ∃ k < S.p, S.G k 0 = x := by
  obtain ⟨j,hj,rfl⟩ := hx
  refine ⟨(j+S.p-S.h)%S.p,Nat.mod_lt _ S.pos,?_⟩
  have l : S.h ≤ j+S.p := S.hh.le.trans (Nat.le_add_left _ _)
  rw [S.G_zero,Nat.add_mod_mod,Nat.add_sub_of_le l,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

/-- Each limiting mark has a label with convergent translation and slope. -/
public theorem orbit (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (m : a ∈ E A U) : ∃ k b, Track A (U : Filter ι) k a b := by
  obtain ⟨x,hx,tx⟩ := m
  have pick (i : ι) : ∃ k < (A i).p, x i ∈ (A i).Z → (A i).G k 0 = x i := by
    by_cases y : x i ∈ (A i).Z
    · obtain ⟨k,hk,e⟩ := (A i).time y
      exact ⟨k,hk,fun _ ↦ e⟩
    exact ⟨0,(A i).pos,fun z ↦ (y z).elim⟩
  choose k hk e using pick
  have g : Tendsto (fun i ↦ (A i).G (k i) 0) (U : Filter ι) (𝓝 a) :=
    tx.congr' (hx.mono fun i hi ↦ (e i hi).symm)
  have q : ∀ᶠ i in (U : Filter ι), (A i).d (k i) ∈ closedBall (0:ℂ) 16 := by
    filter_upwards [contact mu (‖a‖+1),bound_lim g] with i u h
    exact mem_closedBall_zero_iff.mpr
      (u _ (hk i).le 0 (by simpa only [norm_zero] using (show 0 ≤ ‖a‖+1 by positivity)) h).1
  obtain ⟨b,_,s⟩ := take_limit (isCompact_closedBall _ _) q
  exact ⟨k,b,Eventually.of_forall hk,g,s⟩

/-- The limiting translation determines the label eventually, and hence
determines the limiting derivative. -/
public theorem Track.unique (t : Track A (U : Filter ι) k a b)
    (u : Track A (U : Filter ι) j a d) : k =ᶠ[(U : Filter ι)] j ∧ b = d := by
  have l := t.start.dist u.start
  rw [dist_self] at l
  have same : k =ᶠ[(U : Filter ι)] j := by
    filter_upwards [t.lt,u.lt,l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
      with i hk hj h
    exact not_not.mp (fun ne ↦ h.not_ge ((A i).G_separated hk hj ne))
  exact ⟨same,tendsto_nhds_unique (t.slope.congr' (same.mono fun i h ↦ congrArg (A i).d h))
    u.slope⟩

end MandelbrotArea.Periods.Stationary.Focus
