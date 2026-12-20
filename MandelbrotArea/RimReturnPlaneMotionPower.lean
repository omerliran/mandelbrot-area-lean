module

public import MandelbrotArea.RimReturnPlaneMotionFirst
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
# Iterating in the coordinates of the first visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
/-- Passing between the normalized phase map and the actual orbit. -/
public lemma lag_power (s : InfiniteReturns c) (k i j m : ℕ) (z : ℂ) :
    (lagMap c k i j)^[m] z =
      ((quad c)^[m*(j-i)] (critical i c+critical k c*z)-critical i c)/critical k c := by
  induction m with
  | zero =>
    rw [iterate_zero_apply,zero_mul,iterate_zero_apply,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (s.no_center _)]
  | succ m ih =>
    rw [iterate_succ_apply',ih,lag_step s,Nat.succ_mul,add_comm (m*(j-i)),iterate_add_apply]

public lemma lag_power_deriv (s : InfiniteReturns c) (k i j m : ℕ) (z : ℂ) :
    deriv ((lagMap c k i j)^[m]) z =
      deriv ((quad c)^[m*(j-i)]) (critical i c+critical k c*z) := by
  have F : HasDerivAt (fun v ↦ critical i c+critical k c*v) (critical k c) z := by
    have h := ((hasDerivAt_id' z).const_mul (critical k c)).const_add (critical i c)
    rw [mul_one] at h
    exact h
  have H := (((state c (critical i c+critical k c*z) (m*(j-i))).2.comp z F).sub_const
    (critical i c)).div_const (critical k c)
  rw [funext (lag_power s k i j m),
    (state c (critical i c+critical k c*z) (m*(j-i))).2.deriv]
  exact H.deriv.trans (mul_div_cancel_right₀ _ (s.no_center _))

public lemma lag_power_zero (s : InfiniteReturns c) (k i j m : ℕ) :
    ‖(lagMap c k i j)^[m] 0‖ =
      ‖Moment.point c k i‖ * dist (sample i j m c) 1 := by
  have E : ((quad c)^[m*(j-i)] (critical i c)-critical i c)/critical k c =
      Moment.point c k i*(sample i j m c-1) := by
    rw [critical_split,Moment.point,sample]
    have p := s.no_center i
    have q := s.no_center k
    field_simp
  rw [lag_power s,mul_zero,add_zero,E,norm_mul,dist_eq_norm]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
