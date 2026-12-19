module

public import MandelbrotArea.RadialSumCandidateGridRound
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Separation of numerical and geometric scales on a validated orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

variable {h : ℕ}

public lemma budget (d : n ≤ h) : 512^n * radius h ≤ 1/10^14 := by
  rw [radius,mul_one_div,div_le_div_iff₀ (size h) (by positivity)]
  have t : (512:ℝ)^n ≤ 1024^h :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (512:ℝ) ≤ 1024) _).trans
      (pow_le_pow_right₀ (by norm_num) d)
  rw [J]
  push_cast
  norm_num
  linarith [show (0:ℝ)<1024^h by positivity]

public lemma coarse (d : n ≤ h) : 8^n * radius h ≤ 1/4 := by
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 512) n) (small h).le).trans
    ((budget d).trans (by norm_num))

public lemma fine (d : n ≤ h) : 64^n * radius h ≤ 1/10^14 := by
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (64:ℝ) ≤ 512) n) (small h).le).trans
    (budget d)

public lemma little (h : ℕ) : radius h ≤ 1 := by
  have a := coarse (Nat.zero_le h)
  norm_num at a
  linarith

public lemma radius_sq (h : ℕ) : radius h ^ 2 ≤ radius h := by
  nlinarith [little h,small h]

public lemma base (n : ℕ) : 1 ≤ (8:ℝ)^n := one_le_pow₀ (by norm_num)
public lemma big (n : ℕ) : 1 ≤ (64:ℝ)^n := one_le_pow₀ (by norm_num)

public lemma square (n : ℕ) : (8:ℝ)^n*8^n=64^n := by rw [← mul_pow]; norm_num

public lemma derivative_sq {t : ℂ} (d : n ≤ h) (a : ‖z‖ ≤ 8^n)
    (r : ‖t‖ ≤ ‖z‖+64^n*radius h) : ‖t‖^2 ≤ ‖z‖^2 + 1/(H:ℝ) := by
  have i : ‖z‖*(64^n*radius h) ≤ 1/10^14 := by
    apply le_trans (mul_le_mul_of_nonneg_right a (by have := small h; positivity))
    rw [← mul_assoc,← mul_pow]
    norm_num
    convert budget d using 1
    norm_num
  have j := fine d
  have v : 0 ≤ 64^n*radius h := by have := small h; positivity
  have q : (64^n*radius h)^2 ≤ 64^n*radius h := by nlinarith
  rw [H]
  push_cast
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) r 2]

public lemma tiny (d : n ≤ h) : 8^n * radius h ≤ 1/10^14 := by
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 512) n) (small h).le).trans
    (budget d)

public lemma a2 (d : n ≤ h) (t : ℝ) (u : t ≤ 3) :
    2*t*(8^n*radius h) + 8^n*radius h*(8^n*radius h) + radius h + radius h ^ 2 ≤
      8^(n+1)*radius h := by
  have s := small h
  have l : radius h ≤ 8^n*radius h := le_mul_of_one_le_left s.le (base n)
  have v := coarse d
  rw [pow_succ (8:ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right u (s.le.trans l),
    mul_le_mul_of_nonneg_right v (s.le.trans l),mul_le_mul_of_nonneg_right (l.trans v) s.le]

public lemma error_size (h n : ℕ) (t : ℝ) (u : t ≤ 3) :
    2*t*(64^n*radius h ^ 2) + 8^n*radius h*(8^n*radius h) + radius h ^ 2 +
      radius h ^ 2 * radius h ≤ 64^(n+1)*radius h ^ 2 := by
  have a : 8^n*radius h*(8^n*radius h)=64^n*radius h ^ 2 := by
    rw [← square]
    ring
  have s := sq_nonneg (radius h)
  have l : radius h ^ 2 ≤ 64^n*radius h ^ 2 := le_mul_of_one_le_left s (big n)
  rw [a,pow_succ (64:ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right u (s.trans l),
    mul_le_mul_of_nonneg_left (little h) s]

public lemma d2 (d : n ≤ h) (t : ℝ) (u : t ≤ 3) :
    2*(t+8^n*radius h)*(64^n*radius h) + 2*(8^n*radius h)*8^n + radius h ^ 2 ≤
      64^(n+1)*radius h := by
  have a : 2*(8^n*radius h)*8^n=2*(64^n*radius h) := by rw [← square]; ring
  have s := small h
  have l : radius h ≤ 64^n*radius h := le_mul_of_one_le_left s.le (big n)
  have v := coarse d
  rw [a,pow_succ (64:ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add u v) (s.le.trans l),radius_sq h]

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
