module

public import MandelbrotArea.RimReturnPlaneFlatDetect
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
# Quantitative comparison of logarithmic derivatives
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

/-- A small collision controls all scalar defects with bounded local
pole contribution. This estimate is homogeneous in the second field. -/
public lemma compare (Ω : Source c k r ρ A B δ)
    (m : 1 ≤ M) (d₀ : 2*M ≤ R) (p : Polar.Bound c k M R)
    (q : Duo.Pair c k i j T σ (1/2))
    (d₁ : 0 < d) (v : d < σ) (w : d ≤ 1)
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (μ₀ : 0 < μ) (y : μ ≤ ‖Moment.charge c k j i‖)
    (f : R*(40*π*Real.sqrt (Moment.fraction c i j)) ≤ μ/2)
    (g : Column c k (2*R) a F Y₁)
    (D : AnalyticOnNhd ℂ G (closedBall (Moment.point c k i) d))
    (E : ∀ z, TestedOn c k M z → ‖F z-G z‖ ≤ C)
    (W : 0 ≤ C) :
    velocity c i ≠ velocity c j ∧
      μ*‖a‖ ≤ 2*‖velocity c i - velocity c j‖*(R*Y₁+C) := by
  obtain ⟨U,V⟩ := absorb (x:=velocity c i - velocity c j) (y:=a)
    (C:=R*Y₁+C) μ₀ f (fun _ j ↦ y.trans (detect Ω m d₀ p q d₁ v w H g D E j))
  have r₀ : 0 ≤ R := by linarith only [m,d₀]
  rw [max_eq_right (add_nonneg (mul_nonneg r₀ g.cost) W)] at V
  exact ⟨sub_ne_zero.mp U,V⟩

/-- The correction for the velocity relative to the final time grows
at most logarithmically with distance from the scale. -/
public lemma relative (Ω : Source c k r ρ A B δ)
    (l : n ≤ k) (m : 1 ≤ R) (t : 1 ≤ T) (h : ‖Moment.point c k n‖ ≤ T) :
    Column c k R (velocity c n - velocity c k) (Duo.difference c k n k)
      (132*π*Real.log (40*A*T)) := by
  have a := one_pos.trans_le Ω.norm
  have x := one_pos.trans_le t
  have y := norm_pos_iff.mpr (Ω.returns.no_center k)
  have j : 1 ≤ 40*A*T := by
    linarith only [Ω.norm,mul_le_mul_of_nonneg_left t a.le]
  have p := Real.log_nonneg j
  apply from_budget Ω l le_rfl m (by positivity)
  apply (FlightResponse.difference_budget Ω l).increase
  have G (i : ℕ) (w : ‖Moment.point c k i‖ ≤ T) :
      FlightResponse.gauge c k i A ≤ Real.log (40*A*T) := by
    have z := norm_pos_iff.mpr (Ω.returns.no_center i)
    unfold FlightResponse.gauge
    apply Real.log_le_log (by positivity)
    rw [Moment.point,norm_div] at w
    rw [div_div_eq_mul_div,div_le_iff₀ y]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ y).mp w) a.le]
  have v : ‖Moment.point c k k‖ ≤ T := by
    rwa [Moment.point,div_self (Ω.returns.no_center _),norm_one]
  linarith only [mul_le_mul_of_nonneg_left (G n h) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (G k v) Real.pi_pos.le]

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
