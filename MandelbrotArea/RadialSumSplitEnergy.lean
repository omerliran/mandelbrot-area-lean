module

public import MandelbrotArea.RadialSumSplitWeights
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
# An exact real-root formula for each Taylor contribution to the full radial sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial

public theorem flip_amplitude (A : ℚ[X]) (u : Node p) :
    amplitude A (flip p u) = conj (amplitude A u) := by
  have e : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  rw [amplitude,amplitude,flip_coordinate,aeval_def,aeval_def,← eval_map,← eval_map,
    ← eval_map_apply,Polynomial.map_map,e]

public theorem score_norm (A : ℚ[X]) (u : Node p) :
    score p A (realPoint u) = ‖amplitude A u‖^2 := by
  apply Complex.ofReal_injective
  rw [score_eq,mass,flip_amplitude,Complex.mul_conj,Complex.normSq_eq_norm_sq]

public theorem sum_score (p : ℕ) (A : ℚ[X]) :
    ∑ x ∈ select p, score p A x = ∑ u : Node p, ‖amplitude A u‖^2 := by
  rw [points,Finset.sum_image (real_inj p).injOn]
  exact Finset.sum_congr rfl fun u _ ↦ score_norm _ u

@[expose] public def energy (p k : ℕ) :=
  (k:ℝ) * ∑ x ∈ select p, score p (Arithmetic.jet p k) x

public theorem energy_eq (p k : ℕ) : energy p k = contribution p k := by
  simp only [energy,sum_score,contribution,TracePair.size,amplitude,Arithmetic.jet_eval]

public theorem exact_period (p : ℕ) : HasSum (energy p) (area p / π) :=
  (per_period p).congr_fun (energy_eq p)

public theorem exact_area : HasSum (uncurry energy) (volume.real attracting / π) :=
  contribution_total.congr_fun fun _ ↦ energy_eq _ _

public theorem unweighted :
    HasSum (fun t : ℕ × ℕ ↦ -2*(π:ℂ)*(energy t.1 t.2:ℂ))
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  convert (Complex.hasSum_ofReal.mpr exact_area).mul_left (-2*(π:ℂ)) using 1
  · rfl
  push_cast
  field_simp

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
