module

public import MandelbrotArea.RimReturnPlaneFlatLocal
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
# Detecting the collision against an arbitrary test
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

public theorem detect (Ω : Source c k r ρ A B δ)
    (m : 1 ≤ M) (d₀ : 2*M ≤ R) (p : Polar.Bound c k M R)
    (q : Duo.Pair c k i j T σ (1/2))
    (d₁ : 0 < d) (v : d < σ) (w : d ≤ 1)
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (g : Column c k (2*R) a F Y₁)
    (D : AnalyticOnNhd ℂ G (closedBall (Moment.point c k i) d))
    (E : ∀ z, TestedOn c k M z → ‖F z-G z‖ ≤ C)
    (e : velocity c i - velocity c j = u*a) :
    ‖Moment.charge c k j i‖ ≤
      R*(40*π*Real.sqrt (Moment.fraction c i j))+‖u‖*(R*Y₁+C) := by
  have t : 1 ≤ 2*R := by linarith only [m,d₀]
  have L := close Ω (q.first.le.trans q.last) q.last t q.small
  let W := R*(40*π*Real.sqrt (Moment.fraction c i j))+‖u‖*(R*Y₁+C)
  have Q := Moment.detect_local Ω.returns q.first q.separate d₁ v (G:=fun z ↦ u*G z)
    (fun z b ↦ analyticAt_const.mul (D z b)) (A:=W) (by
      intro z b
      have J := H z b
      have U := norm_sub_le_norm_sub_add_norm_sub (Duo.difference c k i j z) (u*F z) (u*G z)
      rw [← mul_sub,norm_mul] at U
      refine (U.trans (add_le_add (L.compare m d₀ p g e J)
        (mul_le_mul_of_nonneg_left (E z J) (norm_nonneg _)))).trans_eq ?_
      unfold W
      ring)
  exact Q.trans (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans Q) d₁) w)

public lemma absorb (e : 0 < μ) (q : X ≤ μ/2)
    (h : ∀ u : ℂ, x = u*y → μ ≤ X + ‖u‖*C) :
    x ≠ 0 ∧ μ*‖y‖ ≤ 2*‖x‖*max 0 C := by
  constructor
  · intro j
    have d := h 0 (by rw [j,zero_mul])
    rw [norm_zero,zero_mul,add_zero] at d
    linarith only [d,q,e]
  by_cases p : y = 0
  · rw [p,norm_zero,mul_zero]
    positivity
  have H := h (x/y) (div_mul_cancel₀ _ p).symm
  have V : μ ≤ 2*(‖x/y‖*max 0 C) := by
    linarith only [H,q,mul_le_mul_of_nonneg_left (le_max_right 0 C) (norm_nonneg (x/y))]
  rwa [norm_div,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr p),
    ← mul_assoc] at V

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
