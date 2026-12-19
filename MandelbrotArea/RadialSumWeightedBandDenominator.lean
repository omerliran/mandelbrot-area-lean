module

public import MandelbrotArea.RadialSumWeightedBandDominance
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
# A coefficient obstruction to an affine numerator with bounded denominator coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Band

variable {q₁ q₂ : ℝ} {G : ℝ → ℝ}

public theorem denominator_identity (c : ContinuousOn G (Icc 0 1))
    (p : ∀ t ∈ Icc (0:ℝ) 1,
      (1+t*(q₁+t*(q₂+t*G t)))*change t = α+t*β) :
    pieces 2 0 + q₁*pieces 1 0 + q₂*pieces 0 0 = 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have H (t : ℝ) (w : t ∈ Icc (0:ℝ) 1) :
      (1+t*(q₁+t*(q₂+t*G t)))*pieces 0 t = α+t*β := by
    rw [pieces_zero w.1 w.2,p t w]
  have h : pieces 0 0 = α := by simpa using H 0 z
  have D : ContinuousOn (fun t ↦ q₂+t*G t) (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.mul c)
  have M : EqOn (pieces 1) (fun t ↦ β-(q₁+t*(q₂+t*G t))*pieces 0 t) (Icc 0 1) := by
    apply quotient 0 (continuousOn_const.sub
      ((continuousOn_const.add (continuousOn_id.mul D)).mul (pieces_continuous 0)))
    intro t w
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,id_eq]
    linarith only [H t w,h]
  have N : EqOn (pieces 2) (fun t ↦ -q₁*pieces 1 t-(q₂+t*G t)*pieces 0 t) (Icc 0 1) := by
    apply quotient 1 ((continuousOn_const.mul (pieces_continuous 1)).sub
      (D.mul (pieces_continuous 0)))
    intro t w
    simp only [Pi.sub_apply,Pi.mul_apply]
    have a := M w
    have b := M z
    have f := congrArg (fun x ↦ q₁*x) (pieces_step w.1 w.2 0)
    dsimp only at a b f
    linarith only [a,b,f]
  have m := N z
  dsimp only at m
  linarith only [m]

public theorem Estimates.no_affine_numerator (h : Estimates)
    (v : volume.real attracting ≤ 1.5065918956)
    (a : |q₁| ≤ 3) (b : |q₂| ≤ 1) (c : ContinuousOn G (Icc 0 1)) :
    ¬ ∀ t ∈ Icc (0:ℝ) 1, (1+t*(q₁+t*(q₂+t*G t)))*change t = α+t*β := by
  intro p
  have Y := denominator_identity c p
  have f : pieces 2 0 = -(q₁*pieces 1 0+q₂*pieces 0 0) := by linarith only [Y]
  have m := (h.dominates v).2
  rw [f,abs_neg] at m
  apply m.not_ge
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) b)
    (mul_le_mul_of_nonneg_right a (abs_nonneg _))

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
