module

public import MandelbrotArea.RimReturnPlaneActivePass
public import MandelbrotArea.RimReturnPlaneActiveFirst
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
# Complete linear estimate under the restriction to large inputs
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

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

public theorem iteration (k : 1 ≤ K) (t : 0 < ρ) (h : Path X₅ G₅ Z₅ ρ)
    (D : Panel Ψ X₅ G₅ K ρ n) (Y : Atlas G₅ Φ K n)
    (P : 100000*K*budget X₅ 0 K (K*ρ) n ≤ 1) :
    ∀ i ≤ n, Hold Φ Ψ X₅ Z₅ K ρ (budget X₅ 0 K (K*ρ) i) n i := by
  have o := one_pos.trans_le k
  have u := mul_pos o t
  have b (i) (I : i ≤ n) := (mul_le_mul_of_nonneg_left
    (budget_mono u X₅ 0 K I) (by positivity : 0 ≤ 100000*K)).trans P
  intro i
  induction i with
  | zero => exact fun I ↦ first k t D Y h (by simp [budget,velocityCost,variation]) (b 0 I)
  | succ i ih =>
    intro I
    exact pass k t D Y h I (ih (Nat.le_of_succ_le I))
      (prepare k (budget_pos u _ _ _ _).le (b _ I) (next_budget u X₅ 0 K i))

public theorem projection (k : 1 ≤ K) (e : 0 < ε) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧ ∀ {X G Z : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
      {Ψ : ℕ → ℕ → ℂ → ℂ} {n : ℕ},
      Path X G Z ρ → Panel Ψ X G K ρ n → Atlas G Φ K n → variation X n ≤ K →
      ∀ i ≤ n, ‖Z i-X i‖ ≤ ε := by
  have o := one_pos.trans_le k
  have v : 0 < constant K := by unfold constant;positivity
  let ρ := min 1 (min (1/(100000*K*constant K*K)) (ε/(constant K*K)))
  have t : 0 < ρ := by unfold ρ;positivity
  refine ⟨ρ,t,min_le_left ..,?_⟩
  intro X G Z Φ Ψ n h D Y V i I
  have u := mul_pos o t
  have T := budget_le u V (G₅:=0) (by rw [no_charge];exact u.le)
  have F := (budget_mono u X 0 K I).trans T
  have a : ρ*(100000*K*constant K*K) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have b : ρ*(constant K*K) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  have P : 100000*K*budget X 0 K (K*ρ) n ≤ 1 := by
    linarith only [a,mul_le_mul_of_nonneg_left T o.le]
  have R := actual D I (iteration k t h D Y P i I).all
  linarith only [b,F,R,t]
end Active
end Switch
end Riccati
end Signed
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
