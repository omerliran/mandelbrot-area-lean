module

public import MandelbrotArea.RadialSumTransferIndex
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
# Interpolation of the repelling index from long positive powers to arbitrary inverse powers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

variable (M : Motion n)

@[expose] public def weight (z : ℂ) (k : ℕ) (c : ℂ) :=
  (normalized M z c)⁻¹^k * pole (eigen M z c)

public lemma weight_analytic (e : z ∈ phases n) (k : ℕ) : AnalyticAt ℂ (weight M z k) 0 :=
  (((normalized_analytic M e).fun_inv (by rw [normalized_zero M e]; norm_num)).fun_pow _).fun_mul
    (analytic_pole M e)

@[expose] public def valued (k m i : ℕ) :=
  ∑ z ∈ phases n, coeff (fun c ↦ normalized M z c ^ i * weight M z k c) m

public lemma degree (k m : ℕ) : Degree m (valued M k m) := by
  refine Degree.sum _ fun z e ↦ ?_
  have h := normalized_analytic M e
  have u := normalized_zero M e
  have y := weight_analytic M e k
  have w (j : ℕ) (d : j ∈ Finset.range (m+1)) :=
    ((Rotation.powers h u j).mono (Nat.le_of_lt_succ (Finset.mem_range.mp d))).scale
      (coeff (weight M z k) (m-j))
  refine (Degree.sum _ w).congr fun i ↦ ?_
  rw [coeff_mul (h.fun_pow i) y]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

public theorem high (e : 0 < m) (u : 2*m ≤ p) (v : p < 2^n) (k : ℕ) :
    valued M k m (p+k) = (2:ℂ)^n * closed (-p) n m := by
  have y : valued M k m (p+k) = (((2:ℂ)^n)^p)⁻¹ * coeff (index M p) m := by
    rw [←Reversion.scale (index_analytic M p),valued]
    refine (Post.Laurent.sum_coeff _ (fun z c ↦ normalized M z c ^ (p+k) * weight M z k c)
      (fun _ h ↦ ((normalized_analytic M h).fun_pow _).fun_mul (weight_analytic M h _)) _).symm.trans
        (coeff_congr ?_ _)
    have l (z : ℂ) (h : z ∈ phases n) :=
      (normalized_analytic M h).continuousAt.eventually_ne (show normalized M z 0 ≠ 0 by
        rw [normalized_zero M h];norm_num)
    filter_upwards [(eventually_all_finset (phases n)).mpr l] with c d
    rw [index,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z h ↦ ?_
    rw [weight,pow_add,mul_assoc,←mul_assoc (normalized M z c ^ k),
      inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (d z h)),one_mul,Forward.normalized,div_pow,div_eq_mul_inv]
    ring
  rw [y,index_coeff M e u v,inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (pow_ne_zero _ (by norm_num))),
    pow_right_comm (2:ℂ) n p,pow_succ (2:ℂ) p,mul_pow]
  ring

public theorem inverse_index (e : 0 < m) (v : 3*m < 2^n) (k : ℕ) :
    valued M k m 0 = (2:ℂ)^n * closed k n m := by
  have d := (degree M k m).sub ((closed_degree n m k).scale ((2:ℂ)^n))
  have y := regress (k:=2*m+k) d (fun i l ↦ by
    rw [←add_assoc,high M e (by omega) (by omega),Nat.cast_add (i+2*m) k,
      show (k:ℂ)-(↑(i+2*m)+k) = -↑(i+2*m) by ring,sub_self])
  simpa only [Nat.cast_zero,sub_zero,sub_eq_zero] using y

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
