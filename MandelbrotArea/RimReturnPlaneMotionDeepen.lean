module

public import MandelbrotArea.RimReturnPlaneMotionLongFree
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
# Pulling back a long moving preimage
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
/-- Pull back a moving preimage through any number of steps for
which the earlier critical values avoid it. The branch is specified
at the central parameter. -/
public theorem deepen (p : 0 < R) (w : Pull c R m Y)
    (h : ∀ a ∈ ball c R, ∀ i < n, critical i a ≠ Y a)
    (g : (quad c)^[n] z = Y c) :
    ∃ Z, Pull c R (m+n) Z ∧ Z c = z ∧ ∀ a ∈ ball c R, (quad a)^[n] (Z a) = Y a := by
  induction n generalizing z with
  | zero =>
    rw [iterate_zero_apply] at g
    exact ⟨Y,w,g.symm,fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨F,W,E,H⟩ := ih (fun a l i v ↦ h a l i (by omega)) (z:=quad c z) g
    have J (a : ℂ) (l : a ∈ ball c R) : F a-a ≠ 0 := by
      apply sub_ne_zero.mpr
      intro t
      apply h a l n (by omega)
      have B := H a l
      rw [t] at B
      rwa [critical_eq]
    obtain ⟨Z,o,_,M⟩ := (W.ana.fun_sub analyticOnNhd_id).exists_root J (by decide : (2:ℕ) ≠ 0)
    have A := M c (mem_ball_self p)
    rw [E,quad,add_sub_cancel_right] at A
    have D {T : ℂ → ℂ} (L : AnalyticOnNhd ℂ T (ball c R))
        (Q : ∀ a ∈ ball c R, F a-a = T a^2) (t : T c = z) :
        Pull c R (m+(n+1)) T ∧ T c = z ∧ ∀ a ∈ ball c R, (quad a)^[n+1] (T a) = Y a := by
      refine ⟨W.down _ L Q,t,?_⟩
      intro a l
      rw [iterate_succ_apply,quad,← Q _ l,sub_add_cancel]
      exact H a l
    rcases eq_or_eq_neg_of_sq_eq_sq z (Z c) A with x|x
    · exact ⟨Z,D o M x.symm⟩
    · exact ⟨-Z,D o.neg (by simpa only [Pi.neg_apply,neg_sq] using M) x.symm⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
