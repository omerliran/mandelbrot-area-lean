module

public import MandelbrotArea.RadialSumRealPoleSummed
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
# The inverse multiplier trace retains its Taylor gap under every positive power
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

namespace Common

open Gap

public lemma nonfixed (t : 0 < n) (k : ℕ) (c : ℂ) :
    ∑ z ∈ fixed c n \ fixed c 1, (mulAt c z n)⁻¹ ^ k =
      ∑ p ∈ n.divisors.erase 1, exactPower p (n*k/p) c := by
  have a : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
  have e := decompose_power t c k
  unfold powerTrace at e
  rw [Finset.sum_sdiff_eq_sub (fixed_inclusion one_pos (one_dvd _) t),e,
    Finset.sum_erase_eq_sub a,Nat.div_one,sub_right_inj,exactPower,fixed_points]
  refine Finset.sum_congr rfl fun z h ↦ ?_
  have y := weight_pow (show point c z 1 = z from (fixed_iff one_pos).mp h) n
  rw [one_mul] at y
  simp only [y,pow_mul,inv_pow]

variable (M : Motion n)

@[expose] public def total (k : ℕ) (c : ℂ) :=
  ∑ z ∈ phases n, M.reciprocal z c ^ k

public lemma analytic (k : ℕ) : AnalyticAt ℂ (total M k) 0 :=
  Finset.analyticAt_fun_sum _ fun z h ↦ (M.reciprocal_analytic z h).fun_pow k

public theorem graded (k q : ℕ) :
    Graded n q (fun z c ↦ M.reciprocal z c ^ k) := by
  induction k generalizing q with
  | zero => simpa only [pow_zero] using graded_const 1 n q
  | succ k ih =>
    simp only [pow_succ]
    exact grade_product (fun z h ↦ (M.reciprocal_analytic z h).fun_pow k)
      M.reciprocal_analytic ih M.reciprocal_graded q

public theorem gap (k : ℕ) (u : 0 < q) (b : q < n) :
    coeff (total M k) q = 0 := by
  unfold total
  rw [coeff_fin _ (fun z h ↦ (M.reciprocal_analytic z h).fun_pow k)]
  exact Grade.vanishes (graded M k q) u b

public lemma decomposition (k : ℕ) :
    (fun c ↦ total M k c - M.reciprocal 1 c ^ k) =ᶠ[𝓝[≠] 0]
      fun c ↦ ∑ p ∈ n.divisors.erase 1, exactPower p (n*k/p) c := by
  filter_upwards [M.identifies,M.eventually_injective.filter_mono nhdsWithin_le_nhds] with c d j
  rw [total,← Finset.sum_erase_eq_sub (one_phase _ M.pos),← nonfixed M.pos,← d,
    Finset.sum_image (j.mono (Finset.erase_subset _ _))]
  rfl

public lemma fixed_power (N : Motion (n*k)) :
    (fun c ↦ M.reciprocal 1 c ^ k) =ᶠ[𝓝 0] N.reciprocal 1 := by
  have h := (M.analytic 1 (one_phase _ M.pos)).continuousAt.tendsto
  have l := (N.analytic 1 (one_phase _ N.pos)).continuousAt.tendsto
  rw [M.initial 1 (one_phase _ M.pos),inv_one] at h
  rw [N.initial 1 (one_phase _ N.pos),inv_one] at l
  filter_upwards [M.one,N.one,(h.add l).eventually_ne (show (1:ℂ)+1 ≠ 1 by norm_num)] with c a b e
  have s : M.move 1 c ^ 2 + c = M.move 1 c := (fixed_iff one_pos).mp a
  have t : N.move 1 c ^ 2 + c = N.move 1 c := (fixed_iff one_pos).mp b
  have d : N.move 1 c = M.move 1 c := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (N.move 1 c - M.move 1 c) * (M.move 1 c + N.move 1 c - 1) = 0 by
      linear_combination t - s)).resolve_right (sub_ne_zero.mpr e))
  have y := weight_pow ((fixed_iff one_pos).mp a) n
  have z := weight_pow ((fixed_iff one_pos).mp a) (n*k)
  rw [one_mul] at y z
  simp only [Motion.reciprocal,d,y,z,pow_mul,inv_pow]

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
