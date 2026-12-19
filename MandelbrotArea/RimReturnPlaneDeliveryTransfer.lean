module

public import MandelbrotArea.RimReturnPlaneDeliveryMass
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
# Pullback of local estimates before the shielded visit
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
open Reach
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- One enlargement of the landing set handles all intermediate steps
of every short inverse branch. -/
public lemma transfer (s : InfiniteReturns c) (a : Budget c 0 F X) (g : X ≤ 1)
    (p : 0 < r) (q : S ⊆ ball (0:ℂ) T) (t : 0 < T)
    (m : 48*r < d) (e : d ≤ R) (v : 48*r*T ≤ d*ε)
    (h : lands c k o R S) (f : Short c k o d)
    (A : AnalyticOnNhd ℂ (zoom (critical k c) F) (closedBall o r))
    (u : MeasurableSet (physical (critical k c) (cthickening ε S)))
    (j : physical (critical k c) (cthickening ε S) ⊆ ball (0:ℂ) 4)
    (i : closedBall (critical k c*o) (‖critical k c‖*r) ⊆ ball (0:ℂ) 4)
    (l : (∫ y in physical (critical k c) (cthickening ε S), ‖F y‖) ≤ C)
    (b : z ∈ ball o (r/2)) : ‖zoom (critical k c) F z‖ ≤ (C+1)/(r/8)^2 := by
  have P := norm_pos_iff.mpr (s.no_center k)
  have U := (h.fast e f).shrink (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (by linarith only [p,m] : r ≤ d) P.le))
  have H : closedBall (critical k c*o) (2*(‖critical k c‖*r)) ⊆
      closedBall (critical k c*o) (‖critical k c‖*R) := by
    apply closedBall_subset_closedBall
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [m,e,p] : 2*r ≤ R) P.le]
  apply point_bound P p A (a.integrable.mono_set i) _ b
  have m₀ : 48*(‖critical k c‖*r) < ‖critical k c‖*d := by
    linarith only [mul_lt_mul_of_pos_left m P]
  have v₀ : 48*(‖critical k c‖*r)*T ≤ ‖critical k c‖*d*ε := by
    linarith only [mul_le_mul_of_nonneg_left v P.le]
  exact (mass (critical_bound s.exceptional_mem.1 0) a (mul_pos P p) m₀ q P v₀ t
    (fun y e ↦ h y (H e)) U u j i).trans (add_le_add l g)

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
