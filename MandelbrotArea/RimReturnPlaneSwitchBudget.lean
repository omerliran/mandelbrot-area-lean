module

public import MandelbrotArea.RimReturnPlaneSwitchAllowance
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
# A global bound using variation and the velocity square sum only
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

@[expose] public def budget (X G : ℕ → ℂ) (K ρ : ℝ) (n : ℕ) :=
  (4*ρ+10000*K^4*velocityCost X G n)*Real.exp (10000*K^4*variation X n)

public lemma volume_nn (X : ℕ → ℂ) (n : ℕ) : 0 ≤ variation X n := by
  unfold variation;positivity

public lemma budget_pos (t : 0 < ρ) (X G : ℕ → ℂ) (K : ℝ) (n : ℕ) :
    0 < budget X G K ρ n := by
  have H := velocity_nn X G n
  unfold budget
  positivity

public lemma next_budget (t : 0 < ρ) (X G : ℕ → ℂ) (K : ℝ) (i : ℕ) :
    budget X G K ρ i+10000*K^4*charge (X i) (X (i+1)) (G i) (budget X G K ρ i) ≤
      budget X G K ρ (i+1) := by
  let P := 10000*K^4
  have y : 0 ≤ P := by unfold P;positivity
  have V := velocity_nn X G i
  have L := volume_nn X i
  have H := grow_number (by positivity : 0 ≤ 4*ρ+P*velocityCost X G i)
    (by positivity : 0 ≤ P*variation X i)
    (by positivity : 0 ≤ P*‖X (i+1)-X i‖)
    (by positivity : 0 ≤ P*‖G i*X i‖^2)
  have F : variation X (i+1) = variation X i+‖X (i+1)-X i‖ :=
    Finset.sum_range_succ _ _
  have E : velocityCost X G (i+1) = velocityCost X G i+‖G i*X i‖^2 :=
    Finset.sum_range_succ _ _
  unfold budget charge
  rw [F,E,mul_add (10000*K^4) (variation X i)]
  unfold P at H
  linarith only [H]


public theorem budget_mono (t : 0 < ρ) (X G : ℕ → ℂ) (K : ℝ) :
    Monotone (budget X G K ρ) := by
  apply monotone_nat_of_le_succ
  intro i
  apply le_trans _ (next_budget t X G K i)
  have H := budget_pos t X G K i
  apply le_add_of_nonneg_right
  unfold charge
  positivity

@[expose] public def constant (K : ℝ) :=
  (4+10000*K^4)*Real.exp (10000*K^4*K)

public theorem budget_le (t : 0 < ρ) (L : variation X₅ n ≤ K)
    (V : velocityCost X₅ G₅ n ≤ ρ) :
    budget X₅ G₅ K ρ n ≤ constant K*ρ := by
  have N := velocity_nn X₅ G₅ n
  have I := mul_le_mul_of_nonneg_left V (by positivity : 0 ≤ 10000*K^4)
  have E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left L
    (by positivity : 0 ≤ 10000*K^4))
  unfold budget constant
  apply le_trans (mul_le_mul (add_le_add_right I (4*ρ)) E (by positivity) (by positivity))
  exact le_of_eq (by ring)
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
