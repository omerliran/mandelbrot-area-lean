module

public import MandelbrotArea.RimReturnPlaneSeparatorProfile
public import MandelbrotArea.RimReturnGapNearOrbit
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
# Controlling a fixed number of trips near a periodic orbit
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

/-- One trip around a periodic orbit and a bound for nearby initial points. -/
public structure Turn (c z : ℂ) (Q : ℕ) (R : ℝ) : Prop where
  pos : 0 < Q
  fixed : (quad c)^[Q] z = z
  repels : 1 ≤ ‖mulAt c z Q‖
  change : ∀ y, dist y z < R → dist ((quad c)^[Q] y) z ≤ 36*dist y z

public lemma turn (e : 0 < R) (d : 0 < r) (P : 64*r ≤ R)
    (h : Backward.Inverse c y x Q R) (l : ‖mulAt c x Q‖ ≤ 2)
    (j : Cycle c z Q ε) (u : dist z x < R/32) :
    Turn c z Q r := by
  refine ⟨j.pos,j.returns,j.repels.le,?_⟩
  intro w g
  have H : ∀ v ∈ ball z r, ‖deriv ((quad c)^[Q]) v‖ ≤ 36 := by
    intro v b
    have V : dist v x < R/16 := by
      linarith only [dist_triangle v z x,mem_ball.mp b,u,P,e]
    have Y : dist (mulAt c v Q) (mulAt c x Q) ≤ 34 := by
      apply le_of_mul_le_mul_left _ e
      linarith only [Sweep.NearlyNeutral.slope e h l V,V]
    rw [dist_eq_norm] at Y
    rw [(state c v Q).2.deriv]
    change ‖mulAt c v Q‖ ≤ 36
    linarith only [Y,l,norm_sub_norm_le (mulAt c v Q) (mulAt c x Q)]
  have J := (convex_ball z r).norm_image_sub_le_of_norm_deriv_le
    (fun v _ ↦ (state c v Q).2.differentiableAt) H (mem_ball_self d) (mem_ball.mpr g)
  rwa [j.returns,← dist_eq_norm,← dist_eq_norm] at J

public lemma Turn.repeat_fixed (a : Turn c z Q R) (h : ℕ) :
    (quad c)^[h*Q] z = z ∧ 1 ≤ ‖mulAt c z (h*Q)‖ := by
  rw [Nat.mul_comm,iterate_mul]
  refine ⟨iterate_fixed a.fixed h,?_⟩
  have J : mulAt c z (Q*h) = mulAt c z Q ^ h := by
    induction h with
    | zero => rw [mul_zero,pow_zero]; rfl
    | succ j ih =>
      rw [Nat.mul_succ,NeutralCycle.weight_add,point,a.fixed,ih,pow_succ]
  rw [J,norm_pow]
  exact one_le_pow₀ a.repels

public lemma Turn.repeat_bound (a : Turn c z Q R) (u : h ≤ N)
    (d : dist y z < R/36^N) :
    dist ((quad c)^[h*Q] y) z < R := by
  have H (i : ℕ) (b : i ≤ N) : 36^i * dist y z < R := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 36) b)
      dist_nonneg).trans_lt ((lt_div_iff₀ (by positivity)).mp d)
  suffices W : dist ((quad c)^[h*Q] y) z ≤ 36^h * dist y z from W.trans_lt (H _ u)
  induction h with
  | zero => simp
  | succ i ih =>
    have V := ih (by omega)
    rw [Nat.succ_mul,add_comm,iterate_add_apply,pow_succ',mul_assoc]
    exact (a.change _ (V.trans_lt (H _ (by omega)))).trans
      (mul_le_mul_of_nonneg_left V (by norm_num))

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
