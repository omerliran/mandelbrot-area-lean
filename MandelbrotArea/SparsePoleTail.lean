module

public import MandelbrotArea.SparsePoleExpansion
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
# Coverage by comparison with an arbitrary short initial segment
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

open Surgery.RootFloor Rescaling.Span
variable {D W : ℝ} {h N : ℕ}

public theorem late (s : InfiniteReturns c) (f : ¬ Ample c) (p : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ h : ℕ, n ≤ b*h →
      ‖dyn c n‖ ≤ C*(1+expansion c 0 h)*toll b n * (‖deriv (critical n) c‖+1) := by
  obtain ⟨C,D,u,v,F⟩ := short p
  have w : ∀ᶠ n in atTop, ¬ ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D :=
    not_frequently.mp (fun t ↦ f (Surgery.VariableDisk.repeated v t))
  obtain ⟨N,G⟩ := eventually_atTop.mp w
  refine ⟨C,u,?_⟩
  filter_upwards [eventually_gt_atTop (b*N)] with n l h g
  have y : N < h := lt_of_not_ge fun t ↦
    l.not_ge (g.trans (Nat.mul_le_mul_left b t))
  rcases F s (show 0 < n by omega) (show 0 < h by omega) g with a|⟨H,m,_,z⟩
  · exact a
  exact (G (period H-1) (by omega) ⟨H,by omega,z⟩).elim

public theorem coverage (s : InfiniteReturns c) (p : 0 < b)
    (u : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop, ∃ h : ℕ, n ≤ b*h ∧
      C*(1+expansion c 0 h)*toll b n * (‖deriv (critical n) c‖+1) < ‖dyn c n‖) :
    Ample c := by
  by_contra f
  obtain ⟨C,w,F⟩ := late s f p
  obtain ⟨_,⟨h,l,b⟩,g⟩ := ((u C w).and_eventually F).exists
  exact b.not_ge (g h l)
end SparsePole
end
end MandelbrotArea.Periods
