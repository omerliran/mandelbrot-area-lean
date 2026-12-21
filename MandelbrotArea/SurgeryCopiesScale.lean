module

public import MandelbrotArea.SurgeryCopiesPolar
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
# Local comparison of distances under smooth maps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

@[expose] public def growth (K : ℝ) :=
  Real.exp (Distortion.rate (1/4)*(16*π*K)/2)

public lemma growth_pos (K : ℝ) : 0 < growth K := Real.exp_pos _

public lemma Smooth.distance (s : Smooth K h) (p : ‖a‖ ≤ 5/4)
    (b : ‖x‖ ≤ 2) (e : 1/4 ≤ ‖y‖) :
    dist (h a) (h (localMap a x)) ≤ growth K * dist (h a) (h (localMap a y)) := by
  let H := (localMap a).trans h
  have o : H 0 = h a := by simp [H,local_apply]
  obtain ⟨r,l,m,t⟩ := (s.polar p).radius (by norm_num) (by norm_num) b
  have u : r ≤ dist (H 0) (H y) := by
    by_contra! v
    rw [dist_comm] at v
    obtain ⟨z,i,z'⟩ := m (mem_ball.mpr v)
    exact e.not_gt ((H.injective z') ▸ mem_ball_zero_iff.mp i)
  have g : Real.exp (Distortion.rate (1/4) *
      ∫ _ in Distortion.band (1/4), K) ≤ growth K ^ 2 := by
    rw [growth,sq,← Real.exp_add,add_halves]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Estimate.constant _ s.nonneg).upper
      (Distortion.rate_pos (by norm_num)).le)
  rw [← o]
  change dist (H 0) (H x) ≤ growth K * dist (H 0) (H y)
  apply le_of_sq_le_sq _ (mul_nonneg (growth_pos _).le dist_nonneg)
  rw [mul_pow]
  exact t.trans (mul_le_mul g (pow_le_pow_left₀ l.le u 2) (sq_nonneg _) (sq_nonneg _))

public lemma affine_center (a z : ℂ) :
    localMap a ((3/2:ℂ)*(z-a)) = z := by rw [local_apply];ring

public theorem Smooth.local_bound (s : Smooth K h) (p : ‖a‖ ≤ 5/4)
    (b : dist x a ≤ 4/3) (e : 1/6 ≤ dist y a) :
    dist (h a) (h x) ≤ growth K * dist (h a) (h y) := by
  have d := s.distance (x:=(3/2:ℂ)*(x-a)) (y:=(3/2:ℂ)*(y-a)) p
  rw [affine_center,affine_center] at d
  rw [dist_eq_norm] at b e
  apply d <;> rw [norm_mul] <;> norm_num <;> linarith
end Copies
end
end MandelbrotArea.Periods.Surgery
