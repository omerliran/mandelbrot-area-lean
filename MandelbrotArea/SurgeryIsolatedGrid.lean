module

public import MandelbrotArea.SurgeryIsolatedRegion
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
# Rounding to a dyadic grid based at the observed parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The grid has mesh one eighth of the observation radius. -/
@[expose] public def point (w : ℤ × ℤ) : ℂ :=
  ⟨(w.1:ℝ)/8,(w.2:ℝ)/8⟩

@[expose] public def grid (c : ℂ) (R : ℝ) : ℤ × ℤ :=
  (⌊8*c.re/R⌋,⌊8*c.im/R⌋)

@[expose] public def snap (c : ℂ) (R : ℝ) := (R:ℂ)*point (grid c R)

@[expose] public def place (c : ℂ) (R : ℝ) (w : ℤ × ℤ) :=
  snap c R + (R:ℂ)*point w

public lemma rounding (a : ℝ) (p : 0 < R) :
    |a - R*((⌊8*a/R⌋:ℝ)/8)| ≤ R/8 := by
  have h := (le_div_iff₀ p).mp (Int.floor_le (8*a/R))
  have y := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (8*a/R))
  rw [abs_of_nonneg (by linarith)]
  linarith

public lemma snap_close (c : ℂ) (p : 0 < R) :
    dist c (snap c R) ≤ R/4 := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [snap,point,grid,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  linarith [rounding c.re p, rounding c.im p]

public lemma grid_close (c : ℂ) : dist c (point (grid c 1)) ≤ 1/4 := by
  simpa only [snap,Complex.ofReal_one,one_mul] using snap_close c one_pos

public theorem aperture (c : ℂ) (p : 0 < R) (w : ℤ × ℤ) :
    dist c (place c R w) ≤ (1+‖point w‖)*R := by
  have h := dist_triangle c (snap c R) (place c R w)
  rw [dist_comm (snap c R) (place c R w),dist_eq_norm (place c R w),place,
    add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at h
  unfold place
  linarith [snap_close c p]
end Isolated

end
end MandelbrotArea.Periods.Surgery
