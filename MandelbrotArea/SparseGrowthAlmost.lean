module

public import MandelbrotArea.SparseGrowthTransfer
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
# Sub-square-root logarithmic growth on the critical orbit almost everywhere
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

public theorem parameter_ae : ∀ᵐ c : ℂ ∂volume,
    c ∈ M → Slow (fun n ↦ ‖deriv (critical n) c‖) := by
  filter_upwards [Loss.disks] with c y s
  refine ⟨fun _ ↦ norm_nonneg _,fun ε e ↦ ?_⟩
  filter_upwards [y s _ (half_pos e),(slow_const (by norm_num : (0:ℝ) ≤ 3)).bound _
      (half_pos e)] with n f a
  have b := f.2 n le_rfl 1
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul] at b
  refine (b.trans (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

public theorem missed_ae : ∀ᵐ c : ℂ ∂volume, c ∈ M → ¬ Ample c := by
  rw [ae_iff]
  simpa only [not_imp,not_not] using ample_null

/-- A pointwise upper bound on a common set of full planar measure. -/
public theorem dynamical_ae :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → Slow (fun n ↦ ‖dyn c n‖) := by
  filter_upwards [parameter_ae,missed_ae] with c h m s
  exact transfer s (m s.exceptional_mem.1) (h s.exceptional_mem.1)

public theorem large_null : volume {c : ℂ | InfiniteReturns c ∧ ∃ ε : ℝ, 0 < ε ∧
    ∃ᶠ n : ℕ in atTop, Real.exp (ε*√n) < ‖dyn c n‖} = 0 := by
  have h := ae_iff.mp dynamical_ae
  apply measure_mono_null _ h
  rintro c ⟨s,ε,e,y⟩ f
  obtain ⟨_,p,q⟩ := (y.and_eventually ((f s).bound ε e)).exists
  exact p.not_ge q
end SparseGrowth
end
end MandelbrotArea.Periods
