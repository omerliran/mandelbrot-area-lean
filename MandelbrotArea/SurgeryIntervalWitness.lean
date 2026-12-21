module

public import MandelbrotArea.SurgeryIntervalShift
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
# An obstruction with negligible total endpoint weight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


public structure Witness (c : ℂ) (δ : ℝ) (N : ℕ → ℕ) (S : ℕ → Finset (ℕ × ℕ)) : Prop where
  late : Tendsto N atTop atTop
  separate : ∀ n, Separate (N n+1) (S n)
  big : ∀ n, δ * Renorm.weights c (N n) < ‖shifted c (S n) 0‖
  small : Tendsto (fun n ↦ (∑ l ∈ S n, ends c l) / Renorm.weights c (N n)) atTop (𝓝 0)

public lemma right_floor (s : InfiniteReturns c) (i : ℕ) :
    1 ≤ (4:ℝ)^i * endpoint c (i+1) := by
  induction i with
  | zero => simp [endpoint,dyn,orbit]
  | succ i ih =>
    rw [pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (backward s _) (by positivity))

public lemma cost_floor (s : InfiniteReturns c) (h : Separate (n+1) F)
    (u : F.Nonempty) : 1 ≤ (4:ℝ)^n * ∑ l ∈ F, ends c l := by
  obtain ⟨l,y⟩ := u
  obtain ⟨a,b⟩ := h.bounds l y
  have p := right_floor s (l.2-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l.2)] at p
  refine p.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ?_
    (endpoint_nonnegative ..) (by positivity))
  exact (le_add_of_nonneg_left (endpoint_nonnegative c l.1)).trans
    (Finset.single_le_sum (fun t _ ↦ ends_nonnegative c t) y)

public lemma cheap (s : InfiniteReturns c) (h : Separate (n+1) F) (m : 1 ≤ M)
    (d : 0 < δ) (a : δ * Renorm.weights c n < ∑ l ∈ F, gain c M l) :
    δ * Renorm.weights c n < ‖shifted c F 0‖ ∧
    (∑ l ∈ F, ends c l) / Renorm.weights c n ≤ M⁻¹ ∧
    M ≤ (4:ℝ)^n * Renorm.weights c n := by
  have b := weights_pos c n
  have u := zero_lt_one.trans_le m
  have g := Finset.sum_nonneg (s:=F) (fun l _ ↦ ends_nonnegative c l)
  have y : F.Nonempty := by
    by_contra! r
    rw [r,Finset.sum_empty] at a
    exact (mul_pos d b).not_ge a.le
  simp_rw [gain_eq] at a
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at a
  have D : M * (∑ l ∈ F, ends c l) ≤ Renorm.weights c n := by
    linarith only [a,Intervals.signed_bound c h,mul_pos d b]
  rw [shifted_abs,div_le_iff₀ b,inv_mul_eq_div,le_div_iff₀ u,mul_comm _ M]
  refine ⟨a.trans_le (sub_le_self _ (mul_nonneg u.le g)),D,?_⟩
  have x := mul_le_mul_of_nonneg_left (cost_floor s h y) u.le
  rw [mul_one,mul_left_comm] at x
  exact x.trans (mul_le_mul_of_nonneg_left D (by positivity))
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
