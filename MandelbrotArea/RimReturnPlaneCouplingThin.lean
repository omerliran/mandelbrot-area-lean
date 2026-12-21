module

public import MandelbrotArea.RimReturnPlaneCouplingGrowth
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
# A peak forces flatness without an expansion hypothesis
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

namespace Coupling

/-- No expansion is assumed. A later concentration of velocity
would first force expansion and then contradict absolute flatness.
The total in K is computed entirely at the original parameter. -/
public theorem thin (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B → Bound c k K →
      Revisit c k i j T η δ → ∀ n : ℕ, i ≤ n → n ≤ k →
      ∀ M : ℝ, 1 ≤ M → ‖critical n c‖ ≤ M*‖critical k c‖ →
      ‖critical k c‖^2*‖velocity c n‖ < ε*(1+Real.log M)*K := by
  obtain ⟨C,q,H⟩ := speed_peak b
  obtain ⟨d,r,G⟩ := growth s f b t p (div_pos e q)
  obtain ⟨x,y,F⟩ := orbit_bound s f b t p (show 1 < 1+d by linarith only [r])
    (show 0 < ε/4 by positivity)
  refine ⟨min d x,lt_min r y,?_⟩
  intro k i j K U D V n I J M m P
  by_contra! Z
  have z := positive D
  have l := Real.log_nonneg m
  have a : ε/C*K ≤ ‖partialSum c (n+1)‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ q,mul_comm _ C]
    linarith only [Z,H s U J,mul_nonneg (mul_nonneg e.le l) z.le]
  have A := G U D (V.relax (min_le_left ..)) n I J a
  have W := F U (V.relax (min_le_right ..)) A
    (fun l h ↦ D.sums l h.le) n J M m P
  linarith only [W,Z,mul_le_mul_of_nonneg_left D.total
    (by positivity : 0 ≤ ε*(1+Real.log M)),
    show 0 < ε*(1+Real.log M)*K by positivity]

/-- A substantial signed sum at or after the first visit controls
the entire prefix, even times before the pair. -/
public theorem all_times (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (u : 0 < α) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B → Bound c k K →
      Revisit c k i j T η δ →
      (∃ l, i ≤ l ∧ l ≤ k ∧ α*K ≤ ‖partialSum c (l+1)‖) →
      ∀ n ≤ k, ∀ M : ℝ, 1 ≤ M → ‖critical n c‖ ≤ M*‖critical k c‖ →
      ‖critical k c‖^2*‖velocity c n‖ ≤ ε*(1+Real.log M)*K := by
  obtain ⟨d,r,G⟩ := growth s f b t p u
  obtain ⟨x,y,F⟩ := orbit_bound s f b t p (show 1 < 1+d by linarith only [r]) (half_pos e)
  refine ⟨min d x,lt_min r y,?_⟩
  rintro k i j K U D V ⟨l,I,J,a⟩ n N M m P
  have A := G U D (V.relax (min_le_left ..)) l I J a
  have W := F U (V.relax (min_le_right ..)) A
    (fun l h ↦ D.sums l h.le) n N M m P
  have L := Real.log_nonneg m
  linarith only [W,mul_le_mul_of_nonneg_left D.total (by positivity : 0 ≤ ε*(1+Real.log M))]
end Coupling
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
