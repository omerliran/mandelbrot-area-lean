module

public import MandelbrotArea.SurgeryCircuitJetIntegrate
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Every scaled logarithmic coefficient on a zero-free disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- A zero-free disk bounds every scaled logarithmic coefficient using
only the positive part of the growth. The input f is on the unit disk. -/
public theorem omission (h : AnalyticOnNhd ℂ f (ball 0 1))
    (v : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) (s : Continuous U) (p : 0 < R)
    (b : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖^2 ≤ ‖f 0‖^2 * Real.exp (U (c+R*z)) ∧ 0 ≤ U (c+R*z))
    (m : ℕ) :
    R^2*π*‖logarithmic f m‖ ≤
      ((m:ℝ)+1)*((m:ℝ)+3)*(∫ z in ball c R, U z) := by
  obtain ⟨g,d,_,e⟩ := h.exists_log v
  let W := fun z ↦ g z - g 0
  have r : AnalyticOnNhd ℂ W (ball 0 1) := fun z hz ↦ (d z hz).sub analyticAt_const
  have u : W 0 = 0 := sub_self _
  have k : R^2*π*‖coeff W (m+1)‖ ≤ (((m+1:ℕ):ℝ)+2)*(∫ z in ball c R, U z) := by
    apply integrate s p
    intro t a l
    rw [← rescale U c R t p]
    refine mode r u (div_pos a p).le ((div_lt_one p).mpr l) (Nat.succ_pos _)
      (by fun_prop) ?_
    intro z hz
    let y := ((t/R:ℝ):ℂ)*z
    have q : y ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,show ‖y‖ = _ from norm_mul _ _,hz,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (div_pos a p).le]
      exact (div_lt_one p).mpr l
    obtain ⟨j,i⟩ := b y q
    refine ⟨?_,i⟩
    rw [e y q,e 0 (mem_ball_self one_pos),Complex.norm_exp,Complex.norm_exp,
      ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp] at j
    push_cast at j
    change 2*(g y - g 0).re ≤ U (c+R*y)
    rw [Complex.sub_re]
    linarith only [j]
  rw [log_of_exp h d one_pos e,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  push_cast at k
  unfold W at k
  convert mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)+1 by positivity) using 1 <;> ring
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
