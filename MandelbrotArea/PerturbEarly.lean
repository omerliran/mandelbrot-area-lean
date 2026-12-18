module

public import MandelbrotArea.PerturbDomain
public import MandelbrotArea.Nesting
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# All earlier translates of the round source avoid it
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Renorm.Visits

namespace Round

public lemma early_inj (a : InjOn (coreMap plain x n) (ball 0 r)) (p : i ≤ n) :
    InjOn (coreMap plain x i) (ball 0 r) := by
  have m : coreMap plain x n = (quad x)^[n-i] ∘ coreMap plain x i := by
    funext z
    change (quad x)^[n] _ = (quad x)^[n-i] ((quad x)^[i] _)
    rw [← iterate_add_apply,Nat.sub_add_cancel p]
  rw [m] at a
  exact fun _ b _ d t ↦ a b d (congrArg ((quad x)^[n-i]) t)

public lemma early_free (a : InjOn (coreMap plain x n) (ball 0 r)) (p : i < n) :
    (0:ℂ) ∉ coreMap plain x i '' ball 0 r := by
  rintro ⟨z,w,t⟩
  have d := (early_inj a p).deriv_ne_zero isOpen_ball w (entire x (i+1) z)
  have y := ((entire x i z).differentiableAt.hasDerivAt.pow 2).add_const x
  have u : HasDerivAt (coreMap plain x (i+1))
      (2 * coreMap plain x i z ^ (2-1:ℕ) * deriv (coreMap plain x i) z) z := by
    have q : coreMap plain x (i+1) = fun v ↦ coreMap plain x i v ^ 2 + x := by
      funext v
      exact iterate_succ_apply' (quad x) i (plain (x,v))
    rw [q]
    exact y
  exact d (by rw [u.deriv,t];norm_num)

public lemma early_estimate (a : InjOn (coreMap plain x n) (ball 0 (64*r^2)))
    (p : i < n) (u : z ∈ ball (0:ℂ) r) :
    ‖(quad x)^[i+1] 0‖ ≤ 2 * ‖(quad x)^[i+1] z‖ := by
  have b : AnalyticOnNhd ℂ (coreMap plain x i) (ball 0 (64*r^2)) :=
    fun v _ ↦ entire x i v
  have e := early_inj a p.le
  have k : (0:ℂ) ∉ ball (coreMap plain x i 0) ((64*r^2)*‖deriv (coreMap plain x i) 0‖/4) :=
    fun h ↦ early_free a p (koebe_quarter' b e h)
  rw [mem_ball,dist_zero_left,not_lt] at k
  have g := mem_ball_zero_iff.mp (inside u)
  have s := (physical_growth b e (z:=z^2)
    (by rw [dist_zero_right]; linarith [norm_nonneg (z^2)])).1
  rw [dist_zero_right] at s
  have t := dist_triangle (coreMap plain x i 0) (coreMap plain x i (z^2)) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (coreMap plain x i 0)] at t
  rw [← at_zero,← small_eq x i]
  linarith only [s,k,t,mul_le_mul_of_nonneg_right g.le (norm_nonneg (deriv (coreMap plain x i) 0)),
    mul_nonneg (sq_nonneg r) (norm_nonneg (deriv (coreMap plain x i) 0))]

end Round

open Round
variable {W : ℝ}

public theorem Deep.avoid (h : Deep x n K R) (l : neededSpacing K W ≤ R)
    (d : 1024 ≤ W) (p : 0 < i) (q : i < n+1) (u : z ∈ ball (0:ℂ) (extent x n W)) :
    (quad x)^[i] z ∉ closedBall (0:ℂ) (extent x n W) := by
  cases i with
  | zero => omega
  | succ i =>
    have m := early_estimate ((h.large_inj l).mono ball_subset_closedBall) (by omega : i < n) u
    have a : 2*W ≤ R := by
      apply le_trans _ l
      unfold neededSpacing
      nlinarith only [d,mul_le_mul_of_nonneg_left h.lower (sq_nonneg W)]
    intro y
    have t := mem_closedBall_zero_iff.mp y
    unfold extent at t
    linarith only [t,m,h.earlier _ p (by omega),mul_le_mul_of_nonneg_right a h.pos.le]

end
end MandelbrotArea.Periods.Perturbation
