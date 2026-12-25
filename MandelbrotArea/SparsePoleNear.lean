module

public import MandelbrotArea.PushRingCoverage
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolating in the presence of poles very close to the evaluation point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

public lemma half (p : 0 < k) :
    0 < 1 - 1/(2*(k:ℝ)) ∧ 1/2 ≤ (1 - 1/(2*(k:ℝ)))^k := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast p
  have h : 1/(2*(k:ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨sub_pos.mpr h,?_⟩
  rw [sub_eq_add_neg]
  convert one_add_mul_le_pow (show -2 ≤ -(1/(2*(k:ℝ))) by linarith) k using 1
  field_simp
  ring

public lemma radius (h : Frame c k r v) (q : i ∈ Rings.indices k) :
    r ≤ dist (v i) c ∧ dist (v i) c ≤ 2*(k:ℝ)^3*r :=
  ⟨(le_mul_of_one_le_left h.pos.le (one_le_pow₀ (ip q))).trans (h.lower _ q),
    (h.upper i q).trans (mul_le_mul_of_nonneg_right (cube_le q) h.pos.le)⟩

public lemma close_factor (h : Frame c k r v) (p : 0 < k) (q : i ∈ Rings.indices k)
    (e : 2*(k:ℝ)*dist y c ≤ r) :
    v i ≠ y ∧ ‖(c-v i)/(y-v i)‖ ≤ (1 - 1/(2*(k:ℝ)))⁻¹ := by
  have g := (half p).1
  have a := (radius h q).1
  have w : dist y c ≤ 1/(2*(k:ℝ))*dist (v i) c := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' (by positivity)]
    exact e.trans a
  have f : (1 - 1/(2*(k:ℝ)))*dist (v i) c ≤ dist y (v i) := by
    linarith only [w,dist_triangle (v i) y c,dist_comm (v i) y]
  have d := (mul_pos g (h.pos.trans_le a)).trans_le f
  refine ⟨(dist_pos.mp d).symm,?_⟩
  rw [norm_div,← dist_eq_norm,← dist_eq_norm,dist_comm c,div_le_iff₀ d,← div_eq_inv_mul,
    le_div_iff₀' g]
  exact f

public lemma close_product (h : Frame c k r v) (p : 0 < k)
    (e : 2*(k:ℝ)*dist y c ≤ r) :
    ‖Rings.product (Rings.indices k) v c y‖ ≤ 2 := by
  rw [Rings.product,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ q ↦
    (close_factor h p q e).2).trans ?_
  rw [Finset.prod_const,show (Rings.indices k).card = k by simp [Rings.indices],inv_pow,
    inv_eq_one_div,div_le_iff₀ (pow_pos (half p).1 _)]
  linarith only [(half p).2]
end SparsePole
end
end MandelbrotArea.Periods
