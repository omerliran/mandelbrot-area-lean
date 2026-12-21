module

public import MandelbrotArea.CubicCarveComponent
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

/-!
# A coverage test with bounded derivatives at both times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


/-- Earlier critical values with large exit derivatives are unrestricted. -/
public theorem coverage (b : ℕ) (k : 1 ≤ K) :
    ∃ U : ℝ, K ≤ U ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ ∃ t : ℕ, n+1 ≤ b*t ∧
        ∀ j < t, ‖dyn c (j+1)‖ ≤ U → U*‖critical n c‖ < ‖critical j c‖) → Ample c := by
  obtain ⟨U,D,u,d,h⟩ := component b k
  refine ⟨U,u,?_⟩
  intro c s Y
  apply Surgery.VariableDisk.repeated d
  rw [frequently_atTop]
  intro N
  obtain ⟨n,⟨E,t,l,g⟩,p⟩ := (Y.and_eventually (eventually_ge_atTop (b*N))).exists
  rcases h s l E with ⟨j,v,x,a⟩|⟨H,v,_,r⟩
  · exact ((g j v a).not_ge x).elim
  have f : N < t := lt_of_not_ge fun w ↦
    (show b*N < b*t by omega).not_ge (Nat.mul_le_mul_left b w)
  exact ⟨period H-1,by omega,H,by omega,r⟩

public theorem necessary (b : ℕ) (k : 1 ≤ K) :
    ∃ U : ℝ, K ≤ U ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K →
        ∀ t : ℕ, n+1 ≤ b*t → ∃ j < t,
          ‖critical j c‖ ≤ U*‖critical n c‖ ∧ ‖dyn c (j+1)‖ ≤ U := by
  obtain ⟨U,u,h⟩ := coverage b k
  refine ⟨U,u,?_⟩
  intro c s f
  by_contra y
  apply f
  apply h s
  apply (not_eventually.mp y).mono
  intro n e
  push Not at e
  obtain ⟨a,t,p,v⟩ := e
  exact ⟨a,t,p,fun j z q ↦ lt_of_not_ge fun w ↦ q.not_gt (v j z w)⟩
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
