module

public import MandelbrotArea.RimReturnPlaneSeparatorMoving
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
# Relative size of a moving preimage on the parameter disk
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span

/-- A uniform bound on the ratio to the marked orbit point,
starting from the meeting alone. -/
public theorem marked_ratio (s : c ∉ attracting)
    (v : 0 < R) (u : Schottky.clear c R (n+1))
    (q : 0 < D) (w : r+D ≤ R) (h : 1 ≤ H) (y : r ≤ H*D)
    (p : 1 ≤ B) (l : i ≤ n) (g : j ≤ n)
    (F : Pull c R (j+1) Z)
    (W : ∀ b ∈ zeros c n, ‖Z c‖^2 ≤ B*dist b c)
    (z : x ∈ ball c r) :
    ‖Z x/critical i x‖ ≤ Punctures.cost (2*H) B*Span.thickness H+1 := by
  obtain ⟨Y,G⟩ := Span.nearest v u
  obtain ⟨k,m,J⟩ := G.root
  have V : Punctures.Core c R r D (2*H) := ⟨q,by linarith only [w],by linarith only [y]⟩
  have O := mem_ball.mp z
  have P : dist (quad c (Z c)) c ≤ B*dist (Y c) c := by
    rw [quad,dist_eq_norm (Z c ^ 2+c),add_sub_cancel_right,norm_pow]
    exact W _ G.member
  have Q := Span.compare_roots u V g m F.forward J
    (mem_closedBall_self (dist_nonneg.trans O.le)) (ball_subset_closedBall z) p P
  change dist (quad x (Z x)) x ≤ _ at Q
  rw [quad,dist_eq_norm (Z x ^ 2+x),add_sub_cancel_right,norm_pow] at Q
  have k₀ := zero_le_one.trans (Punctures.cost_one p (2*H))
  have A := Q.trans (mul_le_mul_of_nonneg_left (G.uniform s q w h y z l) k₀)
  have N := u x (V.inside (ball_subset_closedBall z)) i (Nat.lt_succ_of_le l)
  have B₁ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr N)
  have B₂ : ‖Z x/critical i x‖^2 ≤ Punctures.cost (2*H) B*Span.thickness H := by
    rw [norm_div,div_pow,div_le_iff₀ B₁,mul_assoc]
    exact A
  nlinarith only [B₂,sq_nonneg (‖Z x/critical i x‖-1)]

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
