module

public import MandelbrotArea.RadialSumCutTubeSieve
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Convergence of the truncated resolvents in the two analytic regions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

public lemma coefficients (q : ℕ) (c : ℂ)
    (u : Summable (fun n ↦ channelAt q n f)) :
    Summable (fun n ↦ channelAt q n (fun z ↦ c * f z)) := by
  refine (u.mul_left c).congr fun n ↦ ?_
  simp only [channelAt,scalar_moment]
  split <;> simp

public lemma convergence (q : ℕ) (b : ℂ)
    (u : Summable (fun n ↦ channelAt q n (resolvent b))) :
    Tendsto (fun N ↦ partialTransform q N b) atTop (𝓝 (Deform.transform q b)) :=
  u.hasSum.tendsto_sum_nat.const_mul _

public theorem inner (t : q.Prime) (e : ‖b‖ < Cusp.level q) :
    Tendsto (fun N ↦ partialTransform q N b) atTop (𝓝 (Deform.transform q b)) := by
  have d : Summable (fun n ↦ channelAt q n (Inner.cauchy b)) :=
    (Cusp.absolutely t e).prod_symm.prod.congr fun n ↦
      (Cusp.channel_series t ((Cusp.within t.pos).mpr e) n).tsum_eq
  apply convergence
  rw [show resolvent b = (fun x ↦ (-1:ℂ)*Inner.cauchy b x) by
    funext x;rw [resolvent,Inner.cauchy,← neg_sub x b,inv_neg,neg_one_mul]]
  exact coefficients _ _ d

public theorem outer_region (t : q.Prime) (h : Wide q z) (y : z ≠ 0) :
    Tendsto (fun N ↦ partialTransform q N ((q:ℂ)^2/z)) atTop
      (𝓝 (Deform.transform q ((q:ℂ)^2/z))) := by
  have d : Summable (fun n ↦ channelAt q n (Deform.resolvent q z)) :=
    (Deform.absolutely h).prod_symm.prod.congr fun n ↦ (geometric_channel h n).tsum_eq
  have e : Summable (fun n ↦ channelAt q n (ridge q z)) :=
    (d.mul_left (Deform.speed q z^(q-1))).congr fun n ↦ (ridge_channel t h n).symm
  have u : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  apply convergence
  rw [show resolvent ((q:ℂ)^2/z) = (fun x ↦ Deform.speed q z * ridge q z x) by
    funext x
    rw [resolvent,ridge,Deform.speed,show (q:ℂ)^2/z-x=(q^2/z)*(1-z/q^2*x) by field_simp,
      mul_inv,inv_div]]
  exact coefficients _ _ e

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
