module

public import MandelbrotArea.LocalCubicTargetRegion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Two early visits with close complex derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

namespace Region
variable (h : Region c n i N R A)
include h

public lemma close (a : j ∈ hits c (critical i c) i A) :
    j ≤ i ∧ 2*dist (critical j c) (critical n c) ≤ R ∧
    dist (critical j c) (critical i c) ≤ A := by
  obtain ⟨d,e,_⟩ := Finset.mem_filter.mp a
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp d),
    by linarith only [h.room,h.pos,e,dist_triangle (critical j c) (critical i c) (critical n c)],e⟩

public lemma pair (s : NoShort c (n+1)) (t : Start c (critical n c) m R)
    (v : 0 < m) (z : n+1 ≤ q*m) (p : 0 < N) (b : 1 ≤ B)
    (d : 128*(q:ℝ)^2*(q*(64*B)^2+1) < N) :
    ∃ k ∈ hits c (critical i c) i A, ∃ j ∈ hits c (critical i c) i A,
      k < j ∧ j-k < m ∧ B*dist (dyn c k) (dyn c j) < ‖dyn c k‖ := by
  have l := h.time
  have q₀ : 0 < q := Nat.pos_of_ne_zero fun e ↦ by simp [e] at z
  have x := norm_pos_iff.mpr (s.weaken (show i ≤ n+1 by omega)).nonzero
  have y := h.geometry
  have u := count_bound (s.weaken (Nat.succ_le_succ l)) (h.start t)
    h.pos y.1 v (by linarith only [h.pos,y.1,y.2.2]) y.2.2 h.width
  exact Grouping.pair (N:=N) (q:=q) (half_pos x) b (fun _ a ↦ h.range a) (fun j e ↦
    (Nat.lt_succ_of_le ((h.close e).1.trans l)).trans_le z)
    (large_count q₀ p d (relative_time z l) u)

public lemma inverse (t : Start c (critical n c) m R)
    (a : j ∈ hits c (critical i c) i A) (l : k < j) (e : j-k < m) :
    Backward.Inverse c (critical j c) (critical k c) (j-k) (R/2) := by
  have p : 0 < R := by
    linarith only [h.room,h.pos,dist_nonneg (x:=critical i c) (y:=critical n c)]
  refine land (by positivity) ?_ ?_
  · rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  intro x u
  linarith only [t x (by omega),(h.close a).2.1,dist_triangle (critical x c) (critical j c)
    (critical n c)]

end Region

public lemma multiplier (l : k < j)
    (d : B*dist (dyn c k) (dyn c j) < ‖dyn c k‖) :
    B*‖mulAt c (critical k c) (j-k)-1‖ < 1 := by
  rw [dist_comm,dist_eq_norm,chain_rule l.le,← sub_one_mul,norm_mul,← mul_assoc] at d
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c k))
  rwa [one_mul]

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
