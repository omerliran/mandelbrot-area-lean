module

public import MandelbrotArea.RimReturnPlaneLinearResponseTube
public import MandelbrotArea.DiskComparison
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# A zero on the inner disk and bounds for both derivatives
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

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

public lemma near (h : Tube c n R L) (d : dist a c ≤ R) :
    ‖critical n a-(a-c)*deriv (critical n) c‖ ≤ 9/8*‖critical n c‖ := by
  have G := h.approx a a d (by rw [dist_self];exact h.thickness.le)
  rw [← critical_eq,sub_right_comm] at G
  linarith only [G,norm_sub_norm_le
    (critical n a-(a-c)*deriv (critical n) c) (critical n c)]

/-- A center well inside the parameter disk, by comparison with
the linear term alone on the half-radius circle. -/
public theorem locate (h : Tube c n R L) :
    ∃ a : ℂ, dist a c ≤ R/2 ∧ critical n a = 0 := by
  have p := h.rad
  apply Return.zero_of_comparison (G := fun z ↦ (z-c)*deriv (critical n) c)
    (half_pos p) (critical_entire n) (by fun_prop)
    (mem_closedBall_self (by positivity)) (by simp)
  intro a M
  rw [mem_sphere] at M
  apply (near h (by linarith only [M,p] : dist a c ≤ R)).trans_lt
  rw [norm_mul,← dist_eq_norm,M]
  linarith only [h.tangent,h.end_value]

public lemma param_bound (h : Tube c n R L) (d : dist a c ≤ R/2)
    (z : critical n a = 0) :
    ‖deriv (critical n) a‖ * (R/2) ≤ 6*‖critical n c‖ := by
  have p := h.rad
  have M : MapsTo (critical n) (ball a (R/2)) (closedBall (critical n a) (6*‖critical n c‖)) := by
    rw [z]
    intro x hx
    have u : dist x c ≤ R := by linarith only [dist_triangle x a c,mem_ball.mp hx,d]
    apply mem_closedBall_zero_iff.mpr
    have G := norm_sub_norm_le (critical n x) ((x-c)*deriv (critical n) c)
    rw [norm_mul,← dist_eq_norm] at G
    linarith only [G,near h u,h.tangent,h.end_value,
      mul_le_mul_of_nonneg_right u (norm_nonneg (deriv (critical n) c))]
  exact (le_div_iff₀ (half_pos p)).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    (critical_entire n).differentiableOn M (half_pos p))

public lemma phase_bound (h : Tube c n R L) (d : dist a c ≤ R) :
    ‖dyn a n‖ * L ≤ ‖critical n c‖/4 := by
  have M : MapsTo ((quad a)^[n]) (ball a L) (closedBall ((quad a)^[n] a) (‖critical n c‖/4)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    have u := h.approx a y d (mem_ball.mp hy).le
    have v := h.approx a a d (by rw [dist_self];exact h.thickness.le)
    let F := fun y ↦ (quad a)^[n] y-critical n c-(a-c)*deriv (critical n) c
    rw [show (quad a)^[n] y-(quad a)^[n] a = F y - F a by unfold F;ring]
    exact (norm_sub_le _ _).trans (by unfold F;linarith only [u,v])
  have K := (le_div_iff₀ h.thickness).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    ((iterate_entire a n).differentiableOn.mono (subset_univ _)) M h.thickness)
  rwa [(state a a n).2.deriv] at K
end Tangent
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
