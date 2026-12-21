module

public import MandelbrotArea.RimReturnPlaneAllowanceAnchor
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
# Nearest-center inequality in terms of two parameter velocity sums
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

/-- Distance inequality for any comparison path f. Only the first
moment uses the terminal discrepancy. -/
public theorem reference (b : 1 ≤ B) :
    ∃ η > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {f : ℕ → ℂ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → f 0 = 0 → 0 < K →
      distance f (n+1) ≤ K → ‖critical k c‖^2 * amount c (gap c f) (n+1) ≤ K →
      ‖critical k c‖^2 * chargeSum c (gap c f) n ≤ K^2 →
      η*‖critical k c‖^2 < K*proximity c n := by
  obtain ⟨η,p,H⟩ := disk b
  refine ⟨η,p,?_⟩
  intro c k n f K s U I E J D W Q
  apply H s U I _ (anchor_control c E J D)
  refine ⟨fun i ↦ mul_nonneg (inv_pos.mpr J).le (norm_nonneg _),?_,?_⟩
  · rw [amount_scale,mul_left_comm,inv_mul_le_iff₀ J,mul_one]
    exact W
  rw [charge_scale,mul_left_comm,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact Q

public lemma ratio_zero (s : InfiniteReturns c) (i : ℕ) :
    ratio c (gap c 0) i = ‖velocity c i‖ := by
  rw [ratio,gap,Pi.zero_apply,sub_zero,mul_comm,← reaction_product s,
    mul_div_cancel_right₀ _ (norm_pos_iff.mpr (s.no_center i)).ne']

@[expose] public def speeds (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ‖velocity c i‖

@[expose] public def moment (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖partialSum c (i+1)‖*‖velocity c i‖

public theorem velocity_test (b : 1 ≤ B) :
    ∃ η > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → 0 < K →
      ‖critical k c‖^2 * speeds c n ≤ K →
      ‖critical k c‖^2 * moment c n ≤ K^2 →
      η*‖critical k c‖^2 < K*proximity c n := by
  obtain ⟨η,p,H⟩ := reference b
  refine ⟨η,p,?_⟩
  intro c k n K s U I P W Q
  apply H s U I (f:=0) rfl P
  · simpa [distance] using P.le
  · simpa only [amount,ratio_zero s,speeds] using W
  simpa only [chargeSum,ratio_zero s,gap,Pi.zero_apply,sub_zero,moment] using Q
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
