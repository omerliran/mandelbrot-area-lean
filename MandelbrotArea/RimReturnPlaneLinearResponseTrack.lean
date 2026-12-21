module

public import MandelbrotArea.RimReturnPlaneLinearResponseBound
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
# Uniform tangent estimate on phase and parameter disks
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

/-- A cost threshold on the original scale controls the relative
error, even at intermediate times. There is no center-distance,
mass, or coverage hypothesis in this estimate. -/
public theorem shifted_track (b : 1 ≤ B) (e : 0 < ε) :
    ∃ θ > (0:ℝ), ∀ {c a y : ℂ} {k n : ℕ} {Z : ℕ → ℂ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      debit c a y Z n ≤ θ*‖critical k c‖^2 →
      ∀ i ≤ n, ‖(quad a)^[i] y-critical i c-Z i‖ ≤ ε*‖critical i c‖ := by
  obtain ⟨A,h,H⟩ := FlightWindow.source b
  have o := one_pos.trans_le h
  let θ := min (1/(1024*A)) (ε/(8*A))
  have y₁ : 0 < θ := by unfold θ; positivity
  have t : θ*(1024*A) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have u : θ*(8*A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨θ,y₁,?_⟩
  intro c a y k n Z s U I X i J
  have M := (debit_mono c a y Z J).trans X
  have Ω := H s U (norm_nonneg _)
  let R := ‖critical k c‖^2/A
  have r : 0 < R := Ω.clear.pos
  have Q : debit c a y Z i ≤ R/16/64 := by
    apply le_of_mul_le_mul_left _ o
    have W : A*R = ‖critical k c‖^2 := Ω.scale
    linarith only [W,mul_le_mul_of_nonneg_left M o.le,
      mul_le_mul_of_nonneg_right t (sq_nonneg ‖critical k c‖)]
  have K := shifted_error s (by positivity : 0 < R/16) (fun l g ↦ by
    rw [show 16*(R/16) = R by ring]
    exact Ω.injective (g.trans (J.trans I))) Q
  have G := Ω.clear.slope (J.trans I)
  change R*‖dyn c i‖ ≤ _ at G
  have V : ‖critical k c‖^2*‖dyn c i‖ ≤ 4*A*‖critical i c‖ := by
    rw [← show A*R = ‖critical k c‖^2 from Ω.scale]
    linarith only [mul_le_mul_of_nonneg_left G o.le]
  linarith only [K,mul_le_mul_of_nonneg_right M (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_left V y₁.le,mul_le_mul_of_nonneg_right u (norm_nonneg (critical i c))]


/-- First-order approximation simultaneous in a parameter disk of
radius R and a phase disk of radius L around the moving value. -/
public theorem affine (b : 1 ≤ B) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {c a y : ℂ} {k n : ℕ} {R L : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      dist a c ≤ R → dist y a ≤ L → 24*R*before c n ≤ 1 →
      L + R^2*moment c n ≤ δ*‖critical k c‖^2 →
      ∀ i ≤ n, ‖(quad a)^[i] y-critical i c-(a-c)*deriv (critical i) c‖ ≤
        ε*‖critical i c‖ := by
  obtain ⟨θ,t,H⟩ := shifted_track b e
  refine ⟨θ/6,by positivity,?_⟩
  intro c a y k n R L s U I D Y J O
  apply H s U I
  refine (uniform_debit s D Y J).trans ?_
  linarith only [O,dist_nonneg.trans Y]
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
