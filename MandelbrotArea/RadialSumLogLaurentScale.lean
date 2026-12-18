module

public import MandelbrotArea.RadialSumLogInvertedParametric
public import MandelbrotArea.VanishCoefficients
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
# The scaled critical orbit stabilizes to every fixed order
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

namespace Post.Laurent

open Gap

@[expose] public def root : ℂ → ℂ := ratioAt (Classical.choice (has_motion one_pos))

public lemma analytic_root : AnalyticAt ℂ root 0 := ratio_analytic _
public lemma root_zero : root 0 = 1 := ratio_zero _

public lemma ratio_eq (M : Motion n) :
    ∀ᶠ c in 𝓝 (0:ℂ), ratioAt M c = 1 + c*ratioAt M c^2 := by
  have t : M.move 1 0 ≠ 0 := by rw [M.initial _ (one_phase _ M.pos),inv_one]; norm_num
  filter_upwards [marks M,
    (M.analytic _ (one_phase _ M.pos)).continuousAt.eventually_ne t] with c e d
  have h : (1-c*ratioAt M c)*ratioAt M c = 1 := by
    rw [← mark,e.2.1,ratioAt,mul_inv_cancel₀ d]
  linear_combination h

public lemma equation : ∀ᶠ c in 𝓝 (0:ℂ), root c = 1 + c*root c^2 := ratio_eq _

public lemma same (M : Motion n) : ratioAt M =ᶠ[𝓝 0] root := by
  have a : ContinuousAt (fun c ↦ 1-c*(ratioAt M c + root c)) 0 :=
    (analyticAt_const.fun_sub (analyticAt_id.fun_mul
      ((ratio_analytic _).fun_add analytic_root))).continuousAt
  filter_upwards [equation,ratio_eq M,a.eventually_ne (y:=0) (by norm_num)] with c h e d
  apply mul_left_cancel₀ d
  linear_combination e-h

public theorem close (n : ℕ) : Vanishes n (fun c ↦ pos c n-root c) := by
  induction n with
  | zero => exact ⟨_,(pos_analytic 0).fun_sub analytic_root,Eventually.of_forall fun _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨f,b,h⟩ := ih
    refine ⟨_,b.fun_mul ((pos_analytic n).fun_add analytic_root),?_⟩
    filter_upwards [h,equation] with c t e
    rw [pos,pow_succ]
    linear_combination -e + c*(pos c n+root c)*t

public theorem near_geometric (n : ℕ) :
    Vanishes n (fun c ↦ factor c (root c) n - 2*root c) := by
  have a := (close n).times ((pos_analytic n).fun_add
    ((analyticAt_const (v:=(3:ℂ))).fun_mul analytic_root))
  have b := ((close (n+1)).lower (by omega : n ≤ n+1)).times
    ((analyticAt_const (v:=(-4:ℂ))).fun_mul analytic_root)
  have d : 2*pos 0 (n+1) ≠ 0 := by rw [origin_pos]; norm_num
  have l : AnalyticAt ℂ (fun c ↦ 2*pos c (n+1)) 0 :=
    analyticAt_const.fun_mul (pos_analytic _)
  apply ((a.add b).times (l.fun_inv d)).of_eventuallyEq
  filter_upwards [l.continuousAt.eventually_ne d] with c t
  rw [factor]
  have v := right_ne_zero_of_mul t
  field_simp
  ring

@[expose] public def sequence (n : ℕ) (c : ℂ) := jet c (root c) n
@[expose] public def trace (n : ℕ) (c : ℂ) := amplitude n c (root c)

public lemma sequence_analytic (n : ℕ) : AnalyticAt ℂ (sequence n) 0 := jet_analytic analytic_root _
public lemma trace_analytic (n : ℕ) : AnalyticAt ℂ (trace n) 0 := amplitude_analytic analytic_root _

public theorem stable (h : j < n) :
    coeff (sequence (n+1)) j = coeff (fun c ↦ 2*root c*sequence n c) j := by
  refine compare_coeff ?_ (sequence_analytic _)
    ((analyticAt_const.fun_mul analytic_root).fun_mul (sequence_analytic _)) h
  apply ((near_geometric n).times (sequence_analytic n)).of_eventuallyEq
  filter_upwards with c
  rw [sequence,sequence,jet]
  ring

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
