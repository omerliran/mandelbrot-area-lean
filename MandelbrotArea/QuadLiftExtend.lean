module

public import MandelbrotArea.QuadLiftStep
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
# Continuation up to a prescribed radius under an a priori estimate
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
/-- It suffices to keep each inverse with image in U in one compact subset S
of U, where the derivative never vanishes. -/
public theorem extend (d : 0 < R) (o : F c = 0) (v : c ∈ S) (a : AnalyticOnNhd ℂ F univ)
    (s : IsCompact S) (e : ∀ x ∈ S, U ∈ 𝓝 x) (j : ∀ x ∈ S, deriv F x ≠ 0)
    (h : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r → r ≤ R → Disk F c r g U → MapsTo g (ball 0 r) S) :
    ∃ g : ℂ → ℂ, Disk F c R g U := by
  obtain ⟨t,p,k⟩ := uniform s (a.mono (subset_univ _)) e j
  have w (n : ℕ) : ∃ f : ℂ → ℂ, Disk F c (min R ((n:ℝ)*t+t)) f U := by
    induction n with
    | zero =>
      obtain ⟨f,r⟩ := k c v
      rw [Nat.cast_zero,zero_mul,zero_add]
      have b := r.restrict (min_le_right R t)
      have m := r.left.self_of_nhds
      rw [o] at m
      refine ⟨f,m,?_,?_,?_⟩
      · rw [← o]; exact b.analytic
      · intro z hz
        exact b.right z (by rwa [o])
      · intro z hz
        exact b.range (by rwa [o])
    | succ n ih =>
      obtain ⟨g,b⟩ := ih
      have x : 0 < min R ((n:ℝ)*t+t) := lt_min d (by positivity)
      have u : 0 < min R ((↑(n+1):ℝ)*t+t) := lt_min d (by positivity)
      refine step x u ?_ ?_ p ⟨b.origin,b.analytic,b.right,h x (min_le_left _ _) b⟩ k a.continuousOn
      · apply min_le_min le_rfl
        gcongr
        omega
      · rw [← min_add_add_right]
        apply min_le_min (by linarith)
        push_cast
        linarith
  obtain ⟨n,f⟩ := exists_nat_gt (R/t)
  rw [div_lt_iff₀ p] at f
  simpa only [min_eq_left (by linarith : R ≤ (n:ℝ)*t+t)] using w n

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
