module

public import MandelbrotArea.TileGrowthIterate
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

/-!
# A diameter condition for subexponential growth
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Arbitrarily small frequencies of tiles of any fixed positive size
along a choice of levels. -/
@[expose] public def Infrequent (c : ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ t : ℝ, 0 < t → ∃ q U V,
    Level c q U V ∧ N ≤ q ∧ N*(large c q U t).card ≤ q

/-- Under this geometric hypothesis the derivative grows more slowly
than any fixed exponential. -/
public theorem slow (s : InfiniteReturns c) (h : Infrequent c) (l : 1 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ‖dyn c n‖ ≤ K*L^n := by
  obtain ⟨N,t,a,b,F⟩ := finite_test s l
  obtain ⟨q,U,V,w,D,E⟩ := h N a t b
  exact ⟨4^q,by positivity,F w D E⟩

/-- One form convenient when only the sum of the diameters is known. -/
public theorem from_mean
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q U V, Level c q U V ∧ N ≤ q ∧
      ∑ i ∈ Finset.range q, width c q U i ≤ ε*q) : Infrequent c := by
  intro N a t b
  have A : 0 < (N:ℝ) := by exact_mod_cast a
  obtain ⟨q,U,V,H,P,G⟩ := h (t/N) (by positivity) N
  refine ⟨q,U,V,H,P,?_⟩
  have D : (large c q U t).card*t ≤ ∑ i ∈ Finset.range q, width c q U i := by
    calc
      _ = ∑ _i ∈ large c q U t, t := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ large c q U t, width c q U i :=
        Finset.sum_le_sum fun i y ↦ (Finset.mem_filter.mp y).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ ↦ diam_nonneg)
  have R := D.trans G
  rw [div_mul_eq_mul_div,le_div_iff₀ A] at R
  have K : (N:ℝ)*(large c q U t).card ≤ q :=
    le_of_mul_le_mul_right (by linarith only [R]) b
  exact_mod_cast K

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
