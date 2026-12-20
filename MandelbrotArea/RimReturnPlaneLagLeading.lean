module

public import MandelbrotArea.RimReturnPlaneLagComplex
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
# Order of contact and the limit of moving secants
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

/-- Order of contact of a nonidentity germ tangent to the identity. -/
public lemma leading (a : AnalyticAt ℂ F 0) (z : F 0 = 0) (d : deriv F 0 = 1)
    (u : ¬ ∀ᶠ w in 𝓝 (0:ℂ), F w = w) :
    ∃ m : ℕ, 0 < m ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), F w-w = w^(m+1)*h w := by
  have A : AnalyticAt ℂ (fun w ↦ dslope F 0 w-1) 0 :=
    (a.dslope (c:=0)).sub analyticAt_const
  have P (w : ℂ) : w*dslope F 0 w = F w := by
    simpa only [sub_zero,z,smul_eq_mul] using sub_smul_dslope F 0 w
  obtain ⟨m,h,H,r,V⟩ := A.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro v
    apply u
    filter_upwards [v] with w e
    rw [← P w,sub_eq_zero.mp e,mul_one])
  have B : m ≠ 0 := by
    intro W
    have Q := V.self_of_nhds
    simp [W,d] at Q
    exact r Q.symm
  refine ⟨m,Nat.pos_of_ne_zero B,h,H,r,?_⟩
  filter_upwards [V] with w e
  simp only [smul_eq_mul,sub_zero] at e
  rw [pow_succ',mul_assoc,← e,mul_sub,P,mul_one]

public lemma chord (a : AnalyticAt ℂ G 0) (b : ContinuousAt F 0) (z : F 0 = 0)
    (q : ∀ᶠ w in 𝓝[≠] (0:ℂ), F w ≠ w) :
    Tendsto (fun w ↦ (G (F w)-G w)/(F w-w)) (𝓝[≠] (0:ℂ)) (𝓝 (deriv G 0)) := by
  have u : Tendsto F (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa only [z] using b.continuousWithinAt (s:={0}ᶜ) |>.tendsto
  have v : Tendsto (fun w : ℂ ↦ w) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have p := (hasDerivAtFilter_iff_tendsto.mp a.hasStrictDerivAt).comp (u.prodMk_nhds v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine p.congr' ?_
  filter_upwards [q] with w c
  simp only [comp_apply,smul_eq_mul]
  rw [show (G (F w)-G w)/(F w-w)-deriv G 0 =
      (G (F w)-G w-(F w-w)*deriv G 0)/(F w-w) by
    have := sub_ne_zero.mpr c; field_simp,norm_div,div_eq_inv_mul]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
