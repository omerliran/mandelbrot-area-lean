module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedRate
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
import Ray.Schwarz.SchwarzPick

/-!
# Uniform control of a disk map from the norm of its central value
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
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open scoped ComplexConjugate
namespace GuardedLag
variable {σ₁ : ι → ℂ}

public lemma denominator (a : ‖x‖ ≤ M) (y : ℂ) :
    ‖(M:ℂ)^2 - conj x * y‖ ≤ 2*M*(M-‖x‖) + M*‖x-y‖ := by
  have H := norm_sub_le ((M:ℂ)^2-conj x*x) (conj x*(y-x))
  rw [show (M:ℂ)^2 - conj x*x - conj x*(y-x) = (M:ℂ)^2 - conj x*y by ring,
    norm_mul (conj x),Complex.norm_conj,mul_comm (conj x) x,Complex.mul_conj,
    ← Complex.sq_norm,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) a 2)),
    norm_sub_rev y x,Complex.ofReal_pow] at H
  linarith only [H,sq_nonneg (M-‖x‖),mul_le_mul_of_nonneg_right a (norm_nonneg (x-y))]

/-- A quantitative form of constancy at an extremum. -/
public lemma variation (a : AnalyticOnNhd ℂ f (ball c R))
    (b : ∀ x ∈ ball c R, ‖f x‖ ≤ M) (o : 0 < M) (v : r < R)
    (h : z ∈ closedBall c r) :
    (R-r)*dist (f c) (f z) ≤ 2*r*(M-‖f c‖) := by
  let F := fun x : ℂ ↦ f (c+x)
  have j := mem_closedBall.mp h
  have r₀ := dist_nonneg.trans j
  have p := r₀.trans_lt v
  have W {x : ℂ} (d : x ∈ ball (0:ℂ) R) : c+x ∈ ball c R := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using d
  have A : AnalyticOnNhd ℂ F (ball 0 R) := fun x d ↦
    (a _ (W d)).comp (analyticAt_const.fun_add analyticAt_id)
  have B₁ : MapsTo F (ball 0 R) (closedBall 0 M) :=
    fun _ d ↦ mem_closedBall_zero_iff.mpr (b _ (W d))
  have Y := Complex.dist_le_mul_mobius_of_mapsTo_ball
    (A.contDiffOn isOpen_ball.uniqueDiffOn) B₁ (z:=0) (w:=z-c)
    (by simpa using p) (by rw [← dist_eq_norm];exact j.trans_lt v)
  simp only [F,add_zero,add_sub_cancel,map_zero,zero_mul,sub_zero,zero_sub,norm_neg,
    norm_pow,Complex.norm_of_nonneg p.le] at Y
  rw [← dist_eq_norm (f c) (f z),← dist_eq_norm z c] at Y
  have E := denominator (b c (mem_ball_self p)) (f z)
  rw [← dist_eq_norm (f c) (f z)] at E
  have X := Y.trans (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left E (by positivity)) j dist_nonneg
      (mul_nonneg (by positivity) ((norm_nonneg _).trans E))) (sq_nonneg _))
  field_simp at X
  linarith only [X]

end GuardedLag

end WeakReturn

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
