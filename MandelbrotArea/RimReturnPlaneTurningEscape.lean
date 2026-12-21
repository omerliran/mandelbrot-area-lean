module

public import MandelbrotArea.RimReturnPlaneTurningValuation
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
# Expanding coefficients after a stationary value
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
namespace Turning
open Revisit Pivot Still

/-- A vanishing derivative forces the coefficients in the derivative
recursion to be strictly expanding at all subsequent steps for every
valuation above two. -/
public theorem escape (V : ValuationSubring ℂ) (h : V.valuation 2 < 1)
    (e : deriv (critical i) c = 0) :
    1 < V.valuation c ∧ ∀ j ≥ i, 1 < V.valuation (2 * critical j c) := by
  let v := V.valuation
  have U : ∀ n : ℕ, (∀ l < n, v (2*critical l c) < 1) →
      v (deriv (critical n) c) = 1 := by
    intro n
    induction n with
    | zero => intro; rw [initial,map_one]
    | succ n ih =>
      intro H
      have A : v (2*critical n c * deriv (critical n) c) < v 1 := by
        rw [map_mul,ih (fun l g ↦ H _ (Nat.lt_succ_of_lt g)),mul_one,map_one]
        exact H n (Nat.lt_succ_self _)
      rw [(recurrence c n).2,v.map_add_eq_of_lt_right A,map_one]
  obtain ⟨l,g,L⟩ : ∃ l < i, 1 ≤ v (2*critical l c) := by
    by_contra! H
    have R := U i H
    rw [e,map_zero] at R
    exact zero_ne_one R
  rw [map_mul] at L
  have B : 1 < v c := by
    by_contra! A
    have D (n : ℕ) : v (critical n c) ≤ 1 := by
      induction n with
      | zero => exact A
      | succ n ih =>
        rw [(recurrence c n).1]
        apply v.map_add_le _ A
        rw [map_pow,sq]
        exact (mul_le_of_le_one_left zero_le ih).trans ih
    exact L.not_gt ((mul_le_of_le_one_right zero_le (D _)).trans_lt h)
  have C (n : ℕ) : v c ≤ v (critical n c) ∧ v (critical n c) < v (critical (n+1) c) := by
    have J (m : ℕ) (b : v c ≤ v (critical m c)) :
        v (critical m c) < v (critical (m+1) c) := by
      have K : v (critical m c) < v (critical m c ^ 2) := by
        rw [map_pow,sq]
        exact lt_mul_of_one_lt_right (zero_lt_one.trans (B.trans_le b)) (B.trans_le b)
      rwa [(recurrence c m).1,v.map_add_eq_of_lt_left (b.trans_lt K)]
    induction n with
    | zero => exact ⟨le_rfl,J _ le_rfl⟩
    | succ n ih =>
      have T := ih.1.trans ih.2.le
      exact ⟨T,J _ T⟩
  have D : StrictMono (fun m ↦ v (critical m c)) :=
    strictMono_nat_of_lt_succ fun n ↦ (C n).2
  refine ⟨B,fun j J ↦ ?_⟩
  rw [map_mul]
  exact L.trans_lt (mul_lt_mul_of_pos_left (D (g.trans_le J))
    (v.pos_iff.mpr (by norm_num)))
end Turning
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
