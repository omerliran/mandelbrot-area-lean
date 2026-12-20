module

public import MandelbrotArea.RadialSumQuadraticModeError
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# The first area terms on a growing interval of indices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

/-- Allowed number of consecutive Taylor terms for all orders above q. -/
public lemma order_window (t : 0 < q) (b : q < orderOf v.val)
    (d : 16*(n:ℝ) ≤ δ*q^2) (e : j ≤ n) : 16*(j:ℝ)*ratio v ≤ δ := by
  have y : (0:ℝ) < q := by positivity
  have z : (q:ℝ) ≤ orderOf v.val := by exact_mod_cast b.le
  have m : ratio v ≤ 1/(q:ℝ)^2 := by
    unfold ratio discount
    gcongr
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by norm_num))
    m (ratio_positive v).le (by positivity)).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact d

@[expose] public def early (U : ↑components) (v : Turn) (n : ℕ) :=
  ∑ i ∈ Finset.range n, modeArea U v (i+1)

@[expose] public def earlyModel (U : ↑components) (v : Turn) (n : ℕ) :=
  ∑ i ∈ Finset.range n, modelArea U v (i+1)

public lemma early_le (U : ↑components) (v : Turn) (n : ℕ) :
    early U v n ≤ volume.real (target (U,v)).val := by
  have h := (hasSum_nat_add_iff' 1).mpr (mode_sum U v)
  rw [Finset.sum_range_one,mode_eq,Nat.cast_zero,mul_zero,zero_mul,sub_zero] at h
  exact (h.summable.sum_le_tsum (Finset.range n)
    (fun i _ ↦ by rw [mode_eq]; positivity)).trans_eq h.tsum_eq

public lemma early_bound (g : BoundedCollar U δ M)
    (d : 16*(n:ℝ)*ratio v ≤ δ) :
    early U v n ≤ 196*π*M^2*n^2*discount 4 v := by
  have t := ratio_positive v
  have l : 0 ≤ discount 4 v := by unfold discount; positivity
  refine (Finset.sum_le_card_nsmul _ _ (196*π*M^2*n*discount 4 v) ?_).trans_eq ?_
  · intro i e
    have k : i+1 ≤ n := Finset.mem_range.mp e
    have m : 16*((i+1:ℕ):ℝ)*ratio v ≤ δ := by
      refine le_trans ?_ d
      gcongr
    exact (area_bound g m).trans (by gcongr)
  rw [Finset.card_range,nsmul_eq_mul]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
