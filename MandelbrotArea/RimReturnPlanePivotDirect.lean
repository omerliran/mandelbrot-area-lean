module

public import MandelbrotArea.RimReturnPlanePivotAll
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
# Relative control of every bounded visit without a collision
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
namespace Pivot
open Revisit

/-- Convert the absolute reciprocal estimate into relative control
of every position in a bounded band. -/
public lemma direct (x₀ : x ≠ 0) (y₀ : y ≠ 0) (t : 1 ≤ T)
    (e : 0 < ε) (v : ε ≤ 1) (u : ‖y‖ ≤ T*r)
    (h : r*‖x⁻¹-y⁻¹‖ ≤ ε/(2*T)) : ‖x-y‖ ≤ ε*‖y‖ := by
  have a := invert_difference (z:=1) x₀ y₀
  rw [one_div,one_div,norm_one,one_mul] at a
  rw [le_div_iff₀ (by positivity : 0 < 2*T)] at h
  have l : 2*‖x-y‖ ≤ ε*‖x‖ := by
    linarith only [a,mul_le_mul_of_nonneg_right h (norm_nonneg x),
      mul_le_mul_of_nonneg_right u (show 0 ≤ ‖x⁻¹-y⁻¹‖*‖x‖ by positivity)]
  linarith only [l,mul_le_mul_of_nonneg_right v (norm_nonneg (x-y)),
    mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) e.le]

/-- Return values through the final time move little in relative
units, at a cost depending on a single early weight. -/
public theorem positions (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (v : 1 ≤ L) (e : 0 < ε) (N : ℕ) :
    ∃ A δ d : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1/2 ∧ 0 < d ∧ ∀ {k : ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      ∃ m, N*(m+1) < k ∧ T*‖critical k c‖ < ‖critical m c‖ ∧
        ‖critical m c‖ ≤ A*‖critical k c‖ ∧
        (∀ i < m, A*‖critical k c‖ < ‖critical i c‖) ∧
        ∀ a, dist a c ≤ δ*proximity c k → weights c m*dist a c ≤ L*‖critical k c‖^2 →
          ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ →
            ‖critical i a-critical i c‖ ≤ ε*‖critical i c‖ := by
  have p := lt_min e one_pos
  obtain ⟨A,δ,d,u,r,w,o,F⟩ := all_inverse s f b t v
    (div_pos p (show 0 < 2*T by positivity)) N
  refine ⟨A,δ,d,u,r,w,o,?_⟩
  intro k U Y
  obtain ⟨m,G,J,X,D,K⟩ := F U Y
  refine ⟨m,G,J,X,D,?_⟩
  intro a R W i I Q
  have L : a ∈ ball c (proximity c k) :=
    mem_ball.mpr (R.trans_lt (mul_lt_of_lt_one_left (proximity_pos s.exceptional_mem.2 k)
      (by linarith only [w])))
  have H := gap_clear c k a L i (Nat.lt_succ_of_le I)
  exact (direct H (s.no_center i) t p (min_le_right ..) Q (K a R W i I)).trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _))
end Pivot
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
