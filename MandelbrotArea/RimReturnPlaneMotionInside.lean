module

public import MandelbrotArea.RimReturnPlaneMotionBack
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
# Converting a single landing cost into nearby precritical points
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

/-- An expanding local return converts one fixed landing cost
into precritical points arbitrarily close to its base. -/
public theorem bring_inside (v : u ≠ 0) (H : Stretch ((quad c)^[n]) x (r*‖u‖) L M)
    (p : 0 < ρ) (h : 16*ρ ≤ r) (e : 0 < θ)
    (j : dist (u*o) x ≤ ρ*‖u‖) (a : dist ((quad c)^[n] x) x ≤ ρ*‖u‖)
    (b₀ : ρ*‖u‖ + dist ((quad c)^[n] x) x ≤ L*(ρ*‖u‖))
    (s : θ*‖u‖ + dist ((quad c)^[n] x) x ≤ L*(θ*‖u‖))
    (l : Landing c u (m*n) o K) (k₀ : 0 < K) (g : ρ+K ≤ θ*L^m) :
    ∃ w, (quad c)^[m*n] w = 0 ∧ dist w x ≤ 2*θ*‖u‖ ∧
      ‖deriv ((quad c)^[m*n]) w‖ ≤ K*M^m := by
  have U := norm_pos_iff.mpr v
  have P := zero_lt_one.trans H.factor
  obtain ⟨z,f,_,Z,_,D,G⟩ := H.pull (mul_pos p U) (by
    linarith only [mul_le_mul_of_nonneg_right h U.le]) j (mul_pos e U) a b₀ s m
  unfold Landing at l
  rw [Nat.mul_comm m,iterate_mul] at l ⊢
  obtain ⟨w,b,W,Q⟩ := l z f
  refine ⟨w,b,?_,Q.trans (mul_le_mul_of_nonneg_left G k₀.le)⟩
  have T := (mul_le_mul_of_nonneg_left D (dist_nonneg (x:=w) (y:=z))).trans W
  have I := add_le_add ((le_div_iff₀ (pow_pos P m)).mpr T) Z
  apply (dist_triangle w z x).trans
  apply I.trans
  rw [add_left_comm,← add_div]
  have J : (K*‖u‖+ρ*‖u‖)/L^m ≤ θ*‖u‖ :=
    (div_le_iff₀ (pow_pos P m)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right g U.le])
  linarith only [J]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
