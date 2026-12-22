module

public import MandelbrotArea.SurgeryMeanReturnHit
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
# Radial slope at a maximum of the divided difference
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- If the quotient by the linear factor is largest at x, the radial
slope there is at least the norm of the quotient. -/
public lemma edge (v : DifferentiableAt ℂ f x)
    (h : ∀ z, f z = (z-a)*g z) (p : 0 < R) (u : dist x a = R)
    (b : ∀ z ∈ closedBall a R, ‖g z‖ ≤ ‖g x‖) :
    ‖g x‖ ≤ ‖deriv f x‖ := by
  by_contra! e
  have k := v.hasDerivAt.tendsto_slope.norm.eventually (gt_mem_nhds e)
  let y (t : ℝ) : ℂ := x-t*(x-a)
  have s : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have d : Continuous y := by unfold y; fun_prop
    simpa [y] using (d.continuousAt (x:=(0:ℝ))).continuousWithinAt
      (s:=Ioi (0:ℝ)) |>.tendsto
  obtain ⟨t,w,z,j⟩ := ((s.eventually (eventually_nhdsWithin_iff.mp k)).and
    (Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  change 0 < t at z
  have l : ‖x-a‖ = R := (dist_eq_norm ..).symm.trans u
  have i : ‖y t-x‖ = t*R := by
    rw [show y t-x = -(t:ℂ)*(x-a) by unfold y; ring,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_of_nonneg z.le,l]
  have q : ‖y t-a‖ = (1-t)*R := by
    rw [show y t-a = ((1-t:ℝ):ℂ)*(x-a) by unfold y; push_cast; ring,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr j.le),l]
  have m : y t ∈ closedBall a R := by
    rw [mem_closedBall,dist_eq_norm,q]; nlinarith
  have r := mul_le_mul_of_nonneg_left (b _ m) (norm_nonneg (y t-a))
  have d : 0 < ‖y t-x‖ := i.symm ▸ mul_pos z p
  specialize w (norm_sub_pos_iff.mp d)
  rw [slope_def_field,norm_div,div_lt_iff₀ d,i] at w
  have o := norm_sub_norm_le (f x) (f (y t))
  rw [norm_sub_rev, h x, h (y t),norm_mul,norm_mul,l,q] at o
  rw [q] at r
  rw [h (y t),h x] at w
  linarith
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
