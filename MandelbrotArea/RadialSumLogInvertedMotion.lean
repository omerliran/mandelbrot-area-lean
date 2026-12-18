module

public import MandelbrotArea.RadialSumLogInvertedRational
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
# Negative Laurent powers on the full motion disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Post.Inverted

open scoped Classical

@[expose] public def move (m : ℕ) (U : ↑components) (z : ℂ) :=
  primitive m (moved U z) + (-primitive m (central U).val)

public lemma excluded (d : ¬ 1 < period U) (m : ℕ) : move m U = fun _ ↦ 0 := by
  funext z
  rw [move,moved,missing d,add_zero,central_value,add_neg_cancel]

public theorem move_analytic (m : ℕ) (U : ↑components) : AnalyticOnNhd ℂ (move m U) zone := by
  by_cases d : 1 < period U
  · exact fun _ a ↦ ((primitive_analytic m (moved_ne d a)).comp
      (moved_analytic U _ a)).fun_add analyticAt_const
  rw [excluded d]
  exact fun _ _ ↦ analyticAt_const

public lemma local_curve (m : ℕ) (d : 1 < period U) :
    move m U =ᶠ[𝓝 0] fun z ↦ model m U (z^period U) + (-primitive m (central U).val) := by
  filter_upwards [local_moved d] with z h
  rw [move,h,model]

public theorem move_coeff (m : ℕ) (U : ↑components) (n : ℕ) :
    coeff (move m U) n =
      if U ∈ grid n then coeff (model m U) (n/period U) else 0 := by
  by_cases d : 1 < period U
  · have e : AnalyticAt ℂ (fun z ↦ model m U (z^period U)) 0 :=
      (model_analytic m d).comp_of_eq (analyticAt_id.fun_pow _)
        (zero_pow (period_pos U).ne')
    rw [coeff_congr (local_curve m d),coeff_add e analyticAt_const,
      Potential.lacunary (period_pos U) (model_analytic m d)]
    cases n with
    | zero => simp [grid_iff,Reversion.zero,model,deformed_zero d,central_value]
    | succ n => simp [grid_iff,d,Gap.const_coeff]
  rw [excluded d]
  simp [grid_iff,d,coeff]

public lemma outside (m : ℕ) (b : U ∉ grid n) : coeff (move m U) n = 0 := by
  rw [move_coeff,ite_eq_right b]

public lemma bound (m : ℕ) (U : ↑components) (n : ℕ) :
    ‖coeff (move m U) n‖ ≤ 4^(n+m+2) := by
  rw [move_coeff]
  split_ifs with h
  · obtain ⟨u,d,t⟩ := grid_iff.mp h
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.div_pos (Nat.le_of_dvd t d) (period_pos U)).ne'
    rw [Nat.succ_eq_add_one] at hi
    have l : period U*(i+1) = n-1+1 := by
      rw [← hi,Nat.mul_div_cancel' d,Nat.sub_add_cancel t]
    rw [hi,model_coeff m u l,Nat.sub_add_cancel t,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul]
    exact channel_bound u _ _
  rw [norm_zero]
  positivity

public lemma local_sum (m : ℕ) (U : ↑components) (a : z ∈ zone) :
    HasSum (fun n ↦ coeff (move m U) n * z^n) (move m U z) := by
  refine (Complex.hasSum_taylorSeries_on_ball (move_analytic m U).differentiableOn a).congr_fun
    (fun i ↦ ?_)
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
