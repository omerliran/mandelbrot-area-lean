module

public import MandelbrotArea.ParentArc
public import MandelbrotArea.QuotientCycle
public import MandelbrotArea.OrbitContact
public import MandelbrotArea.PerturbCopy
public import MandelbrotArea.RadialSumAccessLifts
public import MandelbrotArea.PowerRegular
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
# The obstruction to a continuous branch of a proper root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Hybrid
open Real (circleAverage)
open NeutralCycle
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- A continuous section of the k-th power on the disk forces k = 1.
Comparison of the two lifts on the circle is enough. -/
public theorem power_section (v : 0 < k) (a : ContinuousOn f (ball 0 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, f z ^ k = z) : k = 1 := by
  let b := (2:ℂ)⁻¹
  have r : ‖b‖ < 1 := by norm_num [b]
  have y := h b (mem_ball_zero_iff.mpr r)
  have u : f b ≠ 0 := by
    intro e
    rw [e,zero_pow v.ne'] at y
    exact (by norm_num [b] : b ≠ 0) y.symm
  let ω := Complex.exp (2 * π * Complex.I / (k:ℂ))
  have j : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k v.ne'
  have m : MapsTo (fun z ↦ b*z^k) (sphere 0 1) (ball 0 1) := by
    intro z hz
    rwa [mem_ball_zero_iff,norm_mul,norm_pow,mem_sphere_zero_iff_norm.mp hz,one_pow,mul_one]
  have l : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have e := Access.power_unique (f:=fun z ↦ f (b*z^k)) (g:=fun z ↦ f b*z)
    (isPreconnected_sphere l 0 1) (a.comp (by fun_prop) m) (by fun_prop) v
    (fun z hz ↦ mul_ne_zero u (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))
    (fun z hz ↦ by rw [h _ (m hz),mul_pow,y])
    (x:=1) (y:=ω) (by simp) (mem_sphere_zero_iff_norm.mpr (j.norm'_eq_one v.ne'))
    (by simp)
  rw [j.pow_eq_one,mul_one] at e
  have d : ω = 1 := mul_left_cancel₀ u (e.symm.trans (mul_one _).symm)
  exact Nat.eq_one_of_dvd_one ((j.pow_eq_one_iff_dvd 1).mp (by rw [d,one_pow]))
end Hybrid

end
end MandelbrotArea.Periods.Surgery
