module

public import MandelbrotArea.RimReturnPlaneBridgeCoverage
public import MandelbrotArea.RimReturnPlaneDuoAnalytic
public import MandelbrotArea.RimReturnPlaneDuoIsolated
public import MandelbrotArea.RimReturnPlaneDuoSlope
public import MandelbrotArea.RimReturnPlaneDuoLonger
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
# Extending a chosen inverse disk across a critical-value gap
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

/-- Extend a chosen branch by one square root. -/
public lemma one_more (p : 0 < R) (h : AnalyticOnNhd ℂ f (ball y R))
    (v : c ∉ f '' ball y R) (e : quad c z = f y)
    (j : ∀ w ∈ ball y R, (quad c)^[n] (f w) = w) :
    ∃ g, Lift c g y (n+1) R ∧ g y = z := by
  have t : AnalyticOnNhd ℂ (fun w ↦ f w-c) (ball y R) :=
    fun _ m ↦ (h _ m).sub analyticAt_const
  obtain ⟨g,a,b,Q⟩ := (Shape.disk_patch y R).choose t
    (fun w m k ↦ v ⟨w,m,sub_eq_zero.mp k⟩) (mem_ball_self p)
    (show f y-c = z^2 by rw [← e,quad,add_sub_cancel_right])
  refine ⟨g,⟨Nat.succ_pos _,p,a,?_⟩,b⟩
  intro w m
  rw [iterate_succ_apply,quad,← Q _ m,sub_add_cancel,j _ m]

/-- Enlargement across an annulus missing all relevant critical
values. A branch through the inner disk determines the choice
even if that disk contains multiple critical values. -/
public theorem enlarge (h : Lift c f y n r) (a : r ≤ R)
    (k : ∀ i < n, critical i c ∈ ball y R → critical i c ∈ ball y r) :
    ∃ g, Lift c g y n R ∧ g y = f y := by
  induction n generalizing f with
  | zero => exact (Nat.lt_irrefl _ h.pos).elim
  | succ n ih =>
    have p := h.radius.trans_le a
    have M : c ∉ (quad c ∘ f) '' ball y r := by
      rintro ⟨w,m,e⟩
      rw [comp_apply,quad,add_eq_right] at e
      exact h.avoids ⟨w,m,eq_zero_of_pow_eq_zero e⟩
    by_cases e : n = 0
    · subst n
      apply one_more (f := id) p analyticOnNhd_id _ h.base (fun _ _ ↦ rfl)
      rintro ⟨z,m,rfl⟩
      have g := k 0 Nat.one_pos (by simpa [critical] using m)
      exact M ⟨_,g,h.inv _ g⟩
    have v : Lift c (quad c ∘ f) y n r := by
      simpa using h.suffix (show 1 < n+1 by omega)
    obtain ⟨g,G,Q⟩ := ih v (fun i l ↦ k i (by omega))
    apply one_more p G.ana _ Q.symm G.inv
    rintro ⟨z,m,u⟩
    have C := G.inv z m
    rw [u,← critical_eq] at C
    have S : z ∈ ball y r := C ▸ k n (by omega) (C.symm ▸ m)
    exact M ⟨z,S,(Continuation.agree h.radius le_rfl a v G Q.symm S).trans u⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
