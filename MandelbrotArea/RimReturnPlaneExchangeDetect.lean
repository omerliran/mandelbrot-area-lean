module

public import MandelbrotArea.RimReturnPlaneExchangeCost
public import MandelbrotArea.RimReturnPlaneExchangeOmit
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
# Residue detection uniform in the first visit derivative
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

public lemma price_pos (p : 1 ≤ A) (t : 1 ≤ T) (m : 1 ≤ M) (w : 0 < η) :
    0 < price A T M η := by
  have g := one_pos.trans_le p
  have i := one_pos.trans_le t
  have h := one_pos.trans_le m
  unfold price
  positivity

public theorem detect (Ω : Source c k r ρ A B δ) (g : Chain c n β₀)
    (l : i < j) (h : j ≤ k) (v : n ≤ j) (y : ‖Moment.point c k j‖ ≤ T)
    (x : ‖Moment.point c k i‖ ≤ T) (w : 0 < η) (e : η ≤ ‖dyn c (j+1)‖)
    (S : Single c k i j σ) (p : 0 < d) (u : d < σ) (t : 1 ≤ T) (m : 1 ≤ M)
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (L : ∀ z, TestedOn c k M z → ‖before c k i j n a β₀ z‖ ≤ X) :
    ‖Moment.charge c k j i‖ ≤ d*(X+‖a‖*(price A T M η * ‖Moment.charge c k j i‖)) := by
  apply Moment.detect_local Ω.returns l S p u (G:=fun z ↦ a*withoutPole c k i n β₀ z)
    (fun z b ↦ analyticAt_const.mul (omit_analytic Ω.returns S u v β₀ _ b))
  intro z b
  have J := H z b
  have Q := norm_sub_le_norm_sub_add_norm_sub (Moment.part c k i z - Moment.part c k j z)
    (a*Moment.corrected c k (form c n β₀) (rate c n) z) (a*withoutPole c k i n β₀ z)
  rw [← mul_sub,norm_mul,omitted Ω.returns g] at Q
  refine Q.trans (add_le_add (L z J) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  split
  next i₀ => exact kernel_bound Ω g i₀ (v.trans h) y x w e m J
  next =>
    rw [norm_zero]
    exact mul_nonneg (price_pos Ω.norm t m w).le (norm_nonneg _)

public lemma separation {Q W Y Z : ℝ} (C₀ : 0 < C) (s : 0 < σ) (b : 0 < B)
    (p : 0 < Q) (g : B ≤ W) (y : 0 ≤ Y) (z : 0 ≤ Z)
    (h : d < σ) (v : W ≤ d*(C*(Y+Z)+Z*(Q*W))) :
    1 ≤ σ*(C/B+Q)*(Y+Z) := by
  have f := b.trans_le g
  apply le_of_mul_le_mul_right _ f
  rw [one_mul]
  calc
    _ ≤ d*(C*(Y+Z)+Z*(Q*W)) := v
    _ ≤ σ*(C*(Y+Z)+Z*(Q*W)) := mul_le_mul_of_nonneg_right h.le (by positivity)
    _ ≤ σ*(C/B+Q)*(Y+Z)*W := by
      rw [mul_assoc σ,mul_assoc σ]
      apply mul_le_mul_of_nonneg_left _ s.le
      field_simp
      linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ C*(Y+Z) by positivity),
        show 0 ≤ B*Q*Y*W by positivity]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
