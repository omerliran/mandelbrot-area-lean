module

public import MandelbrotArea.RimReturnPlaneSeparatorTradePrice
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
# Accounting for the cost of enlarging the disk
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

namespace Compensation
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
open Real (log)

public lemma smaller (q : α < 1)
    (n : 2*(1+α)^2 < (N:ℝ)*(1-α)^2) :
    ∃ s : ℝ, α < s ∧ s < 1 ∧ 2*(1+s)^2 ≤ (N:ℝ)*(1-s)^2 := by
  have H : Continuous (fun x : ℝ ↦ 2*(1+x)^2) := by fun_prop
  have G : Continuous (fun x : ℝ ↦ (N:ℝ)*(1-x)^2) := by fun_prop
  have A : ∀ᶠ x in 𝓝[>] α, 2*(1+x)^2 < (N:ℝ)*(1-x)^2 :=
    (H.continuousAt.eventually_lt G.continuousAt n).filter_mono nhdsWithin_le_nhds
  have B₀ : ∀ᶠ x in 𝓝[>] α, x < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds q)
  obtain ⟨x,a,b,h⟩ := (A.and (B₀.and
    (show ∀ᶠ x in 𝓝[>] α, α < x from self_mem_nhdsWithin))).exists
  exact ⟨x,h,b,a.le⟩

public theorem full_travel (s₀ : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < α) (q : α < 1)
    (n : 2*(1+α)^2 < (N:ℝ)*(1-α)^2) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {k i j : ℕ} {Z : ℂ → ℂ},
      Shielded c k B → i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < j → j ≤ k+1 → Schottky.Pull c (proximity c k) j Z →
      ‖Z c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖*‖mulAt c (Z c) j‖^N ≤ K →
      ∀ a ∈ closedBall c (α*proximity c k),
        ‖dyn a (i+1)‖*‖mulAt a (Z a) j‖^2 ≤ M := by
  obtain ⟨s,a,v,y⟩ := smaller q n
  have g := p.trans a
  obtain ⟨M,m,H⟩ := travel s₀ b t (div_pos p g) ((div_lt_one g).mpr a) g.le v y K
  refine ⟨M,m,?_⟩
  intro k i j Z w l X u o E D P
  have F := H w l X u o E D P
  rwa [← mul_assoc,mul_div_cancel₀ _ g.ne'] at F

end Compensation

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
