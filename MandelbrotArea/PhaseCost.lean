module

public import MandelbrotArea.MovingPair
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
A local center estimate with free choice of orbit time
and of earlier precritical reference points. No parameter derivatives
occur on the right hand side.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a x z : ℂ} {r : ℝ} {n k i j m : ℕ}

public lemma jacobian_bound (h : clear a r (k+m)) (y : 0 < r)
    (e : critical (k+m) a = 0) {u v : ℂ → ℂ}
    (au : AnalyticOnNhd ℂ u (ball a r)) (av : AnalyticOnNhd ℂ v (ball a r))
    (fu : ∀ t ∈ ball a r, critical k t ≠ u t) (fv : ∀ t ∈ ball a r, critical k t ≠ v t)
    (vu : ∀ t ∈ ball a r, v t ≠ u t)
    (sep : ∀ g, Pull a r m g → g a = critical k a →
      (∀ t ∈ ball a r, g t ≠ u t) ∧ (∀ t ∈ ball a r, g t ≠ v t)) :
    r*‖centerDerivative a (k+m)‖*‖dyn a k‖ ≤
      4224*‖dyn a (k+m)‖^2 * cost (critical k a) (u a) (v a) := by
  obtain ⟨g,w,b,l⟩ := Pull.exists_crossing h y e
  have t := sep g w b
  have q := pair y (fun z _ ↦ (critical_entire _).analyticAt z) w.ana
    au av fu fv t.1 t.2 vu b.symm
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
  have p := congrArg norm l
  simp only [norm_mul] at p
  calc
    _ = 2*r*‖dyn a (k+m)‖*(‖dyn a k‖*‖deriv (critical (k+m)) a‖) := by ring
    _ = 2*‖dyn a (k+m)‖^2 * (r*‖deriv (critical k) a - deriv g a‖) := by rw [p]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left q (sq_nonneg ‖dyn a (k+m)‖)]

public theorem phase (h : clear a r (k+m)) (y : 0 < r)
    (e : critical (k+m) a = 0) (s : i < m) (t : j < m)
    (p : (quad a)^[i] x = 0) (q : (quad a)^[j] z = 0) (d : z ≠ x) :
    r*‖centerDerivative a (k+m)‖*‖dyn a k‖ ≤
      4224*‖dyn a (k+m)‖^2 * cost (critical k a) x z := by
  obtain ⟨u,l,b⟩ := moving h (show i ≤ k+m by omega) p y
  obtain ⟨v,w,c⟩ := moving h (show j ≤ k+m by omega) q y
  have fu := misses l h s
  have fv := misses w h t
  rw [← b,← c]
  refine jacobian_bound h y e l.ana w.ana fu fv
    (w.distinct l h (by omega) (by omega) y (by rwa [c,b])) ?_
  intro g hg e
  exact ⟨hg.distinct l h (by omega) (by omega) y (by rw [e]; exact fu a (mem_ball_self y)),
    hg.distinct w h (by omega) (by omega) y (by rw [e]; exact fv a (mem_ball_self y))⟩

public theorem phase_zero (h : clear a r (k+m)) (y : 0 < r)
    (e : critical (k+m) a = 0) (t : j < m)
    (q : (quad a)^[j] z = 0) (d : z ≠ 0) :
    r*‖centerDerivative a (k+m)‖*‖dyn a k‖ ≤
      4224*‖dyn a (k+m)‖^2 * (‖critical k a‖ *
        (|Real.log (‖critical k a‖ / ‖z‖)| + 12)) := by
  simpa only [cost,dist_zero_right] using phase h y e
    (Nat.zero_lt_of_lt t) t (x := 0) rfl q d

end
end MandelbrotArea.Schottky
