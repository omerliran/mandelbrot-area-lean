module

public import MandelbrotArea.RimReturnPlaneResponseTrial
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
# The nonlinear corrections vanish for bounded proposed solutions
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

/-- Once the two nonlinear terms are uniformly small, only the
weighted mean of the linear defects matters. -/
public theorem trial_small (h : 0 ≤ η) (p : 0 ≤ P) (v : 0 ≤ X)
    (D : ∀ i ≤ n, ‖Y₀ i‖ ≤ M)
    (J : ∀ i < n, P*M^2+4*X*‖dyn c i‖*M ≤ η) :
    trial c Y₀ P X n ≤ 6*(defect c Y₀ n+η*weights c n) := by
  induction n with
  | zero =>
    rw [trial,defect,weights_zero]
    linarith only [h,norm_nonneg (1-Y₀ 0)]
  | succ n ih =>
    have R := ih (fun i I ↦ D i (Nat.le.step I))
      (fun i I ↦ J i (Nat.lt_succ_of_lt I))
    have A := D n (Nat.le_succ _)
    have Q := (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) A 2) p)
      (mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ 4*X*‖dyn c n‖))).trans
      (J n (Nat.lt_succ_self _))
    rw [trial,defect,weights_step]
    linarith only [R,mul_le_mul_of_nonneg_right Q
      (by positivity : 0 ≤ ‖dyn c (n+1)‖⁻¹)]

/-- The allowable mean defect does not depend on the size of the
bounded proposed solution. Only the cutoff for the terminal radius does. -/
public theorem corrections (s : InfiniteReturns c) (b : 1 ≤ B) (u : 1 ≤ L)
    (h : 0 < η) (v : 0 < θ) (m : 1 ≤ M) :
    ∃ d > (0:ℝ), ∀ {k i : ℕ} {P : ℝ}, Shielded c k B → ‖critical k c‖ < d →
      i ≤ k → P ≤ L*‖critical k c‖^2 →
      P*M^2+4*(θ*‖critical k c‖^2)*‖dyn c i‖*M ≤ η := by
  have y := one_pos.trans_le m
  have z := one_pos.trans_le u
  obtain ⟨d,p,H⟩ := shrink s b (show 0 < η/(8*θ*M) by positivity)
  refine ⟨min d (min 1 (η/(2*L*M^2))),by positivity,?_⟩
  intro k i P U W I Q
  obtain ⟨A,J,K⟩ := (lt_min_iff.mp W).imp_right lt_min_iff.mp
  have F := (lt_div_iff₀ (by positivity)).mp (H U A I)
  have G := (lt_div_iff₀ (by positivity)).mp K
  have R := mul_le_mul_of_nonneg_right J.le (norm_nonneg (critical k c))
  linarith only [F,G,mul_le_mul_of_nonneg_right Q (sq_nonneg M),
    mul_le_mul_of_nonneg_left R (by positivity : 0 ≤ L*M^2)]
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
