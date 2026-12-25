module

public import MandelbrotArea.SparseGrowthProfile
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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recovering the square root rate by strong induction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparseGrowth
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward.Rings Renorm.Recurrence SparsePole Surgery.RootFloor
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}
variable {h N : ℕ} {D W E : ℝ} {f₀ : ℕ → ℝ}

variable {g : ℕ → ℝ}

public lemma initial (p : f₀ 0 ≤ 1) (N : ℕ) (q : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n < N, f₀ n ≤ Real.exp (profile A ε n) := by
  obtain ⟨i,_,w⟩ := Finset.exists_max_image (range (N+1)) f₀
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let A := max 0 (f₀ i)
  have v : 0 ≤ A := le_max_left ..
  refine ⟨A,v,?_⟩
  intro n l
  by_cases h : n = 0
  · simpa only [h,profile,Nat.cast_zero,Real.sqrt_zero,mul_zero,add_zero,Real.exp_zero] using p
  have m : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have b : (1:ℝ) ≤ √(√(n:ℝ)) := by
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt m)
  have a := (w n (Finset.mem_range.mpr (by omega))).trans (le_max_right (0:ℝ) (f₀ i))
  exact (a.trans (le_mul_of_one_le_right v b)).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ ε*√n)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

public lemma envelope (w : Slow g) (p : f₀ 0 ≤ 1) (v : ∀ n, 0 ≤ f₀ n)
    (y : ∀ᶠ n in atTop, ∃ i : ℕ, 16*i ≤ n ∧ f₀ n ≤ g n * (f₀ i)^2)
    (e : 0 < ε) : ∃ A, ∀ n, f₀ n ≤ Real.exp (profile A ε n) := by
  obtain ⟨N,t⟩ := eventually_atTop.mp ((y.and (w.bound _ (half_pos e))).and
    (eventually_gt_atTop 0))
  obtain ⟨A,a,F⟩ := initial p N e
  refine ⟨A,fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n N with l|l
    · exact F _ l
    obtain ⟨⟨⟨i,d,b⟩,c⟩,z⟩ := t n l
    exact b.trans ((mul_le_mul c (pow_le_pow_left₀ (v i) (ih i (by omega)) 2)
      (sq_nonneg _) (Real.exp_pos _).le).trans (profile_step a e d))

public theorem inherit_rate (w : Slow g) (p : f₀ 0 ≤ 1) (v : ∀ n, 0 ≤ f₀ n)
    (y : ∀ᶠ n in atTop, ∃ i : ℕ, 16*i ≤ n ∧ f₀ n ≤ g n * (f₀ i)^2) :
    Slow f₀ := by
  refine ⟨v,fun ε e ↦ ?_⟩
  obtain ⟨A,h⟩ := envelope w p v y (half_pos e)
  filter_upwards [profile_tail A e] with n b
  exact (h n).trans (Real.exp_le_exp.mpr b)
end SparseGrowth
end
end MandelbrotArea.Periods
