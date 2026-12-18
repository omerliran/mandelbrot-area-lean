module

public import MandelbrotArea.PerturbTransform
public import MandelbrotArea.CubicVacancy
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
# Two-sided distortion of center scores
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

namespace Model
variable (A : Model H T e)

@[expose] public def exponent (e : ℂ) : ℝ := (1+‖e‖)/(1-‖e‖)

public lemma exponent_pos (l : ‖e‖ < 1) : 0 < exponent e :=
  div_pos (by positivity) (sub_pos.mpr l)

public lemma exponent_ge_one (l : ‖e‖ < 1) : 1 ≤ exponent e :=
  (one_le_div (sub_pos.mpr l)).mpr (by linarith [norm_nonneg e])

public lemma score_power {s t : ℝ} (l : ‖e‖ < 1) (p : 0 < s) (q : 0 < t)
    (v : (1-‖e‖)*Real.log (8*t) ≤ (1+‖e‖)*Real.log (8*s)) :
    64*t^2 ≤ (64*s^2) ^ exponent e := by
  have k : Real.log (8*t) ≤ Real.log (8*s)*exponent e := by
    rw [exponent,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr l)]
    linarith only [v]
  rw [show 64*t^2 = (8*t)^2 by ring,show 64*s^2 = (8*s)^2 by ring,
    Real.rpow_def_of_pos (by positivity),Real.log_pow,← Real.log_le_log_iff
      (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  push_cast;linarith only [k]

public theorem score_distortion (h : x ∈ closure attracting) (u : x ∉ attracting)
    (U : ↑components) :
    64*score (A.transform x) (A.copy U) ≤ (64*score x U) ^ exponent e ∧
    64*score x U ≤ (64*score (A.transform x) (A.copy U)) ^ exponent e := by
  have k := A.displacement_estimate h u U A.radius
  have d := A.displacement_floor h u U A.radius
  have b := A.displacement_floor h u U (by norm_num : ‖(0:ℂ)‖ < 1)
  rw [A.at_start h] at b
  rw [A.at_finish] at d
  rw [A.at_start h,A.at_finish] at k
  exact ⟨score_power A.radius (by linarith only [b]) (by linarith only [d]) k.1,
    score_power A.radius (by linarith only [d]) (by linarith only [b]) k.2⟩

public lemma transfer (h : x ∈ closure attracting) (u : x ∉ attracting)
    (t : score x U ≤ K) :
    score (A.transform x) (A.copy U) ≤ (64*K) ^ exponent e / 64 := by
  have j := (A.score_distortion h u U).1
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact j.trans (Real.rpow_le_rpow (by unfold score;positivity)
    (mul_le_mul_of_nonneg_left t (by norm_num)) (exponent_pos A.radius).le)

public theorem infinite_coverage (h : x ∈ closure attracting) (u : x ∉ attracting)
    (p : 0 < K) (t : Set.Infinite {U : ↑components | score x U ≤ K}) :
    Ample (A.transform x) := by
  apply Renorm.Visits.infinite_scores (show 0 < (64*K) ^ exponent e / 64 by positivity)
  apply (t.image A.inj.injOn).mono
  rintro _ ⟨U,b,rfl⟩
  exact A.transfer h u b

end Model

end
end MandelbrotArea.Periods.Perturbation
