module

public import MandelbrotArea.DistortionFamily
public import MandelbrotArea.SurgeryTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Integrated distortion from two squared packing sums and implicit markings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Surgery

/-- Prices and two independent area accounts for a finite set of cuts. -/
public structure Payment (I : Finset ℕ) (P m t a : ℕ → ℝ) (C D : ℝ) : Prop where
  prices : ∀ j ∈ I, 0 ≤ P j
  product : ∀ j ∈ I, P j * (a j)^2 = 1024 * m j * t j
  mass : ∑ j ∈ I, (m j)^2 ≤ C
  widths : ∑ j ∈ I, (t j)^2 ≤ D

variable {I : Finset ℕ} {P m₀ t₀ a₀ : ℕ → ℝ} {C : ℝ} {w₀ : ℕ → ℂ → ℝ}

public theorem Payment.total (q : Payment I P m₀ t₀ a₀ C D) :
    ∑ j ∈ I, P j * (a₀ j)^2 ≤ 1024 * √C * √D := by
  calc
    _ = 1024 * ∑ j ∈ I, m₀ j * t₀ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j u ↦ (q.product j u).trans (mul_assoc ..)
    _ ≤ 1024 * (√C * √D) :=
      mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt I m₀ t₀).trans
        (mul_le_mul (Real.sqrt_le_sqrt q.mass) (Real.sqrt_le_sqrt q.widths)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
    _ = _ := (mul_assoc ..).symm

public lemma Payment.estimate (q : Payment I P m₀ t₀ a₀ C D) (b : 0 ≤ B) (y : 0 ≤ A)
    (e : ∀ j ∈ I, Estimate r (w₀ j) (A*(a₀ j)^2)) :
    Estimate r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x) (16*π*B + A*(1024*√C*√D)) := by
  have u := Estimate.sum (I:=I) (W:=fun j x ↦ P j * w₀ j x) (A₀:=fun j ↦ P j*(A*(a₀ j)^2))
    (fun j d ↦ (e j d).mul (q.prices j d))
  refine ((Estimate.constant r b).add u).mono (add_le_add_right ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.total y)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (mul_left_comm _ _ _).le

/-- The separate implicit equations are local and may depend on the point.
The prices multiply measurable profiles. The profiles may overlap. -/
public theorem Payment.area (q : Payment I P m₀ t₀ a₀ C D)
    (b : 0 ≤ B) (y : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1)
    (e : ∀ j ∈ I, Estimate r (w₀ j) (A*(a₀ j)^2))
    (ac : Surgery.Polar h r)
    (mark : Surgery.Slices h r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x))
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤
      Real.exp (rate r * (16*π*B + A*(1024*√C*√D))) * volume.real U := by
  have g := q.estimate b y e
  exact ((mark.regular ac g).area hr hr' hx sub fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone
      (mul_le_mul_of_nonneg_left g.upper (rate_pos hr).le)) measureReal_nonneg)

/-- If the normalized final conformal radius is y, the spent target area and
the loss at the origin bound each other in the following directions. -/
public structure Retained (I : Finset ℕ) (P a : ℕ → ℝ) (L D y : ℝ) : Prop where
  large : ∀ j ∈ I, L ≤ P j
  final : D + y^2 ≤ 1024^2
  loss : 1024 - y ≤ 2048 * ∑ j ∈ I, a j ^ 2

variable {y : ℝ}

public lemma Retained.control (r : Retained I P a₀ L D y) :
    L * (∑ j ∈ I, a₀ j ^ 2) ≤ ∑ j ∈ I, P j * (a₀ j)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j v ↦ mul_le_mul_of_nonneg_right (r.large j v) (sq_nonneg _)

/-- The price-weighted total is O(1/L), with no restriction on the number of cuts. -/
public theorem Payment.threshold (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L * (∑ j ∈ I, P j * (a₀ j)^2) ≤ 2^42 * C := by
  have k : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q.mass
  let T := ∑ j ∈ I, P j * (a₀ j)^2
  have w : T = 1024 * ∑ j ∈ I, m₀ j * t₀ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j u ↦ (q.product j u).trans (mul_assoc ..)
  have z : T ^ 2 ≤ 1024^2 * (C * D) := by
    rw [w,mul_pow]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq I m₀ t₀).trans
      (mul_le_mul q.mass q.widths (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) k)) (sq_nonneg _)
  have d : L * D ≤ 2^22 * T := by
    have t : D ≤ 2^22 * ∑ j ∈ I, a₀ j ^ 2 := by
      linarith only [r.final,r.loss,sq_nonneg (1024-y)]
    change _ ≤ 2^22 * (∑ j ∈ I, P j * (a₀ j)^2)
    linarith only [mul_le_mul_of_nonneg_left t l.le,r.control]
  change L*T ≤ 2^42*C
  by_cases v : 0 < T
  · apply le_of_mul_le_mul_right _ v
    linarith only [mul_le_mul_of_nonneg_left z l.le,mul_le_mul_of_nonneg_left d k]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos l.le (le_of_not_gt v)) (by positivity)

public theorem Payment.margins (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L^2 * (∑ j ∈ I, a₀ j ^ 2) ≤ 2^42 * C := by
  linarith only [mul_le_mul_of_nonneg_left r.control l.le,q.threshold r l]

public theorem Payment.shrink (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L^2 * (1024 - y) ≤ 2^53 * C := by
  linarith only [mul_le_mul_of_nonneg_left r.loss (sq_nonneg L),q.margins r l]

/-- The integral allowed on each cut may now grow linearly in the threshold. -/
public theorem Payment.estimate_threshold (q : Payment I P m₀ t₀ a₀ C D)
    (u : Retained I P a₀ L D y) (l : 0 < L) (b : 0 ≤ B) (v : 0 ≤ A)
    (e : ∀ j ∈ I, Estimate r (w₀ j) ((A*L)*(a₀ j)^2)) :
    Estimate r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x) (16*π*B + A*(2^42*C)) := by
  have g := Estimate.sum (I:=I) (W:=fun j x ↦ P j * w₀ j x)
    (A₀:=fun j ↦ P j*((A*L)*(a₀ j)^2)) (fun j d ↦ (e j d).mul (q.prices j d))
  refine ((Estimate.constant r b).add g).mono (add_le_add_right ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.threshold u l) v)
  rw [← mul_assoc,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (mul_left_comm _ _ _).le

public theorem Payment.area_threshold (q : Payment I P m₀ t₀ a₀ C D)
    (u : Retained I P a₀ L D y) (l : 0 < L) (b : 0 ≤ B) (v : 0 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1)
    (e : ∀ j ∈ I, Estimate r (w₀ j) ((A*L)*(a₀ j)^2))
    (ac : Surgery.Polar h r)
    (mark : Surgery.Slices h r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x))
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤
      Real.exp (rate r * (16*π*B + A*(2^42*C))) * volume.real U := by
  have g := q.estimate_threshold u l b v e
  exact ((mark.regular ac g).area hr hr' hx sub fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone
      (mul_le_mul_of_nonneg_left g.upper (rate_pos hr).le)) measureReal_nonneg)

end
end MandelbrotArea.Periods.Distortion
