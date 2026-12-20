module

public import MandelbrotArea.RimReturnPlaneLagLeading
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
# The multiplier of a commuting analytic germ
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

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- A locally invertible germ commuting with a nonidentity germ
tangent to the identity has a root of unity as derivative. -/
public theorem resonance (a : AnalyticAt ℂ F 0) (z : F 0 = 0) (d : deriv F 0 = 1)
    (u : ¬ ∀ᶠ w in 𝓝 (0:ℂ), F w = w) (b : AnalyticAt ℂ G 0) (y : G 0 = 0)
    (m : deriv G 0 ≠ 0) (C : ∀ᶠ w in 𝓝 (0:ℂ), G (F w) = F (G w)) :
    ∃ n : ℕ, 0 < n ∧ deriv G 0 ^ n = 1 := by
  obtain ⟨n,N,h,H,r,V⟩ := leading a z d u
  have X : Tendsto G (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [y] using b.continuousAt.tendsto
  have W : ∀ᶠ w in 𝓝[≠] (0:ℂ), w^(n+1) ≠ 0 ∧ F w ≠ w := by
    filter_upwards [self_mem_nhdsWithin,V.filter_mono nhdsWithin_le_nhds,
      (H.continuousAt.eventually (eventually_ne_nhds r)).filter_mono nhdsWithin_le_nhds]
      with w p v q
    have t := pow_ne_zero (n+1) (show w ≠ 0 from p)
    exact ⟨t,sub_ne_zero.mp (by rw [v]; exact mul_ne_zero t q)⟩
  have D := chord b a.continuousAt z (W.mono fun _ t ↦ t.2)
  have A := (b.dslope (c:=0)).continuousAt.tendsto
  rw [dslope_same] at A
  have R := ((A.pow (n+1)).mul (H.continuousAt.tendsto.comp X)).mono_left
    (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  have M : deriv G 0 ^ (n+1) * h 0 = deriv G 0 * h 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq R
      (D.mul (H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [W,V.filter_mono nhdsWithin_le_nhds,
      (X.eventually V).filter_mono nhdsWithin_le_nhds,C.filter_mono nhdsWithin_le_nhds]
      with w j l p c
    have f : w*dslope G 0 w = G w := by
      simpa only [smul_eq_mul,sub_zero,y] using sub_smul_dslope G 0 w
    dsimp only [comp_apply]
    apply mul_left_cancel₀ j.1
    rw [← mul_assoc,← mul_pow,f,← p,← c]
    rw [mul_left_comm,← l,div_mul_cancel₀ _ (sub_ne_zero.mpr j.2)]
  refine ⟨n,N,mul_right_cancel₀ m ?_⟩
  simpa only [pow_succ,one_mul] using mul_right_cancel₀ r M

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
