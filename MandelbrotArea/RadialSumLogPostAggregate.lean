module

public import MandelbrotArea.RadialSumLogPostGrid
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The analytic aggregate near the center of the main cardioid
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

namespace Post

@[expose] public def change (m : ℕ) (U : ↑components) (z : ℂ) :=
  ∑' n, sample m z U n

@[expose] public def aggregate (m : ℕ) (z : ℂ) := ∑' U, change m U z

public lemma change_sum (b : m ≤ 1) (h : ‖z‖ < 1/8) (U : ↑components) :
    HasSum (sample m z U) (change m U z) :=
  ((summable b h).prod_factor U).hasSum

public theorem full (b : m ≤ 1) (h : ‖z‖ < 1/8) :
    HasSum (fun U ↦ change m U z) (aggregate m z) := (summable b h).prod.hasSum

public theorem by_degrees (b : m ≤ 1) (h : ‖z‖ < 1/8) :
    HasSum (fun n ↦ total m n * z^n) (aggregate m z) := by
  have e := summable b h
  unfold aggregate change
  rw [← e.tsum_comm]
  exact e.prod_symm.prod.hasSum.congr_fun fun n ↦ (sample_sum m z n).tsum_eq.symm

public lemma local_expansion (a : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n ↦ coeff f n * z^n) (f z) := by
  obtain ⟨r,b,d⟩ := Metric.mem_nhds_iff.mp a.eventually_analyticAt
  have h : AnalyticOnNhd ℂ f (ball (0:ℂ) r) := fun _ t ↦ d t
  filter_upwards [ball_mem_nhds (0:ℂ) b] with z u
  refine (Complex.hasSum_taylorSeries_on_ball h.differentiableOn u).congr_fun (fun i ↦ ?_)
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public theorem displacement_local : aggregate 1 =ᶠ[𝓝 0] displaced := by
  filter_upwards [local_expansion displaced_analytic,
    ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/8)] with z a h
  have t := by_degrees (le_refl 1) (mem_ball_zero_iff.mp h)
  simp only [displacement_coeff] at t
  exact t.unique a

public theorem logarithm_local : aggregate 0 =ᶠ[𝓝 0] logChange := by
  filter_upwards [local_expansion log_analytic,
    ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/8)] with z a h
  have t := by_degrees zero_le_one (mem_ball_zero_iff.mp h)
  simp only [logarithm_coeff] at t
  exact t.unique a

public theorem change_local (m : ℕ) (d : 1 < period U) :
    change m U =ᶠ[𝓝 0] fun z ↦ model m U (z^period U) - model m U 0 := by
  have e : Tendsto (fun z : ℂ ↦ z^period U) (𝓝 0) (𝓝 0) := by
    have a := (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).pow (period U)
    simpa [zero_pow (period_pos U).ne'] using a
  have j : Function.Injective (fun k : ℕ ↦ period U * (k+1)) :=
    fun _ _ h ↦ Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (period_pos U) h)
  filter_upwards [e.eventually (local_expansion (model_analytic m d))] with z t
  have l := (hasSum_nat_add_iff' 1).mpr t
  rw [Finset.sum_range_one,Reversion.zero,pow_zero,mul_one] at l
  change (∑' n, sample m z U n) = _
  apply HasSum.tsum_eq
  apply (j.hasSum_iff ?_).mp
  · refine l.congr_fun fun i ↦ ?_
    have u := grid_iff.mpr ⟨d,dvd_mul_right (period U) (i+1),
        Nat.mul_pos (period_pos U) (Nat.succ_pos i)⟩
    rw [comp_apply,sample,ite_eq_left u,Nat.mul_div_cancel_left _ (period_pos U),pow_mul]
  intro n y
  apply ite_eq_right
  intro v
  obtain ⟨_,s,h⟩ := grid_iff.mp v
  have b := Nat.div_pos (Nat.le_of_dvd h s) (period_pos U)
  exact y ⟨n / period U - 1,by dsimp; rw [Nat.sub_add_cancel b,Nat.mul_div_cancel' s]⟩

public theorem missing (h : ¬ 1 < period U) (m : ℕ) (z : ℂ) : change m U z = 0 := by
  have e : sample m z U = fun _ ↦ 0 := funext fun n ↦ ite_eq_right fun u ↦ h (grid_iff.mp u).1
  simp [change,e]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
