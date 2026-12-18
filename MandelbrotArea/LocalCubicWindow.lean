module

public import MandelbrotArea.LocalCubicReturn
public import MandelbrotArea.RimReturnGapDebitOne
public import MandelbrotArea.RimReturnGapSubperiodBound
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
# Simultaneous early and late visits in a derivative-dependent window
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

public theorem initial (s : NoShort c (n+1)) :
    ∃ j ≤ n, ‖critical j c‖ < 16*‖critical n c‖ ∧
      (∀ i < j, 16*‖critical n c‖ ≤ ‖critical i c‖) ∧
      share (j+1) (n+1)^3 ≤ 4096*‖dyn c (n+1)‖ := by
  classical
  have p : ∃ i : ℕ, ‖critical i c‖ < 16*‖critical n c‖ :=
    ⟨n,by linarith only [radius_pos s]⟩
  let j := Nat.find p
  have g : ‖critical n c‖ < 16*‖critical n c‖ := by linarith only [radius_pos s]
  refine ⟨j,Nat.find_min' p g,Nat.find_spec p,fun _ r ↦ le_of_not_gt (Nat.find_min p r),?_⟩
  simpa only [share,Nat.cast_add,Nat.cast_one] using
    returns (m:=j+1) s (Nat.succ_pos _) (fun i u ↦
      le_of_not_gt (Nat.find_min p (show i < j by omega)))

public theorem retained :
    ∃ T ε : ℝ, 1 ≤ T ∧ 0 < ε ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      ∃ j ≤ n, ‖critical j c‖ ≤ T*‖critical n c‖ ∧ ε ≤ ‖dyn c (j+1)‖ ∧
        share (j+1) (n+1)^3 ≤ 4096*‖dyn c (n+1)‖ := by
  obtain ⟨L,ε,l,q,H⟩ := Gap.Subperiod.retained
  refine ⟨L*16,ε,by linarith only [l],q,?_⟩
  intro c n s
  have u := no_short_of_out s (n+1)
  have r := radius_pos u
  obtain ⟨j,i,v,_,z⟩ := initial u
  obtain ⟨a,g,b,d⟩ := H s (by positivity : 0 < 16*‖critical n c‖)
    ⟨j,Nat.lt_succ_self j,v.le⟩
  rw [← mul_assoc] at b
  exact ⟨a,by omega,b,d,(pow_le_pow_left₀
    (share_pos (Nat.succ_pos _) (Nat.succ_pos _)).le
    (share_mono _ (show a+1 ≤ j+1 by omega)) 3).trans z⟩

/-- The constants are independent of the size of the derivative and
of the fraction of the orbit under consideration. -/
public theorem window (b : 1 ≤ B) :
    ∃ T ε : ℝ, 1 ≤ T ∧ 0 < ε ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Gap.Shielded c n B → 4096*‖dyn c (n+1)‖ < 1 →
      ∃ j < n, ∃ i < n, n-i ≤ j+1 ∧
        share (j+1) (n+1)^3 ≤ 4096*‖dyn c (n+1)‖ ∧
        ‖critical j c‖ ≤ T*‖critical n c‖ ∧ ε ≤ ‖dyn c (j+1)‖ ∧
        ‖critical i c‖ ≤ T*‖critical n c‖ := by
  obtain ⟨K,ε,l,q,H⟩ := retained
  obtain ⟨T,_,Y⟩ := Gap.ProjectionRate.one b l
  refine ⟨max K T,ε,l.trans (le_max_left _ _),q,?_⟩
  intro c n s h e
  obtain ⟨j,i,v,z,m⟩ := H (n:=n) s
  have g : j < n := by
    rcases i.eq_or_lt with rfl|a
    · have L : share (j+1) (j+1) = 1 := div_self (by positivity)
      rw [L,one_pow] at m
      exact False.elim (e.not_ge m)
    exact a
  obtain ⟨a,u,J,w⟩ := Y s h g v
  exact ⟨j,g,a,u,J,m,v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    z,w.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
