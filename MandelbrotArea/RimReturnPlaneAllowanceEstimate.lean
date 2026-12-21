module

public import MandelbrotArea.RimReturnPlaneAllowanceGrowth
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
# A finite center exclusion test with time-dependent radii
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

/-- A finite expression using only c, the disk radius and the
chosen radii T. The exponential comes solely from the accumulated
relative sizes of the trial shifts. -/
@[expose] public def price (c : ℂ) (R : ℝ) (T : ℕ → ℝ) (n : ℕ) :=
  12*(variation (difference c R T) (n+1)+chargeSum c T n)*Real.exp (24*amount c T n)

public lemma path (s : InfiniteReturns c) (p : ∀ i, 0 ≤ T₀ i) (h : dist a c ≤ R) :
    ∃ Z : ℕ → ℂ, (∀ i, ‖Z i‖ ≤ 2*ratio c T₀ i*‖critical i c‖) ∧
      ∀ n, Response.cost c a Z n ≤ price c R T₀ n := by
  have H : ∀ i, 0 ≤ lag T₀ i := by
    rintro (_|i)
    · rw [lag]
    rw [lag]; exact p i
  obtain ⟨f,D,J⟩ := selection (fun i ↦ (a-c)*partialSum c i) H
  refine ⟨shift c a f,fun i ↦ ?_,fun n ↦ ?_⟩
  · rw [ratio,mul_assoc (2:ℝ),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (s.no_center _)),
      ← mul_assoc]
    exact shift_bound D i
  apply (growth s p D (nonneg _) (mono _) J n).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (add_le_add (comparison_radius h T₀ (n+1)) le_rfl)
    (by norm_num)

public theorem estimate (b : 1 ≤ B) (e : 0 < ε) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {T : ℕ → ℝ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → (∀ i, 0 ≤ T i) →
      price c R T n ≤ θ*‖critical k c‖^2 →
      ∀ a : ℂ, dist a c ≤ R → ∀ i ≤ n, ‖critical i a-critical i c‖ ≤
        (ε+2*ratio c T i)*‖critical i c‖ := by
  obtain ⟨θ,v,H⟩ := Response.track b e
  refine ⟨θ,v,?_⟩
  intro c k n T R s U I p Q a X i J
  obtain ⟨Z,D,F⟩ := path s p X
  have A := H s U I ((F n).trans Q) i J
  linarith only [A,D i,norm_sub_norm_le (critical i a-critical i c) (Z i)]

/-- This test excludes centers throughout the specified closed
parameter disk. Neither a limit nor a hypothesis at other times
beyond the one shielded prefix is required. -/
public theorem exclusion (b : 1 ≤ B) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {T : ℕ → ℝ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → (∀ i, 0 ≤ T i) →
      (∀ i ≤ n, ratio c T i ≤ 1/4) →
      price c R T n ≤ θ*‖critical k c‖^2 → R < proximity c n := by
  obtain ⟨θ,v,H⟩ := estimate b (show (0:ℝ)<1/4 by norm_num)
  refine ⟨θ,v,?_⟩
  intro c k n T R s U I p y Q
  by_contra! D
  let V := closest c n
  have J : period V-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  unfold proximity at D
  rw [dist_comm] at D
  have F := H s U I p Q _ D _ J
  rw [(central_hit V).hit,zero_sub,norm_neg] at F
  linarith only [F,mul_le_mul_of_nonneg_right (y _ J) (norm_nonneg (critical (period V-1) c)),
    norm_pos_iff.mpr (s.no_center (period V-1))]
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
