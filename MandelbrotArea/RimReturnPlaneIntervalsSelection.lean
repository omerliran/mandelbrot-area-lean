module

public import MandelbrotArea.RimReturnPlaneIntervalsVariation
public import MandelbrotArea.RimReturnPlaneIntervalsEnvelope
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
# Disjoint interval estimates in both directions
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

/-- Signed displacement less the allowed error at the two ends. -/
@[expose] public def score (S : ℕ → ℂ) (R : ℕ → ℝ) (t : ℕ × ℕ) :=
  ‖S t.2 - S t.1‖ - (R t.1 + R t.2)

public lemma increments (S : ℕ → ℂ) (p : ∀ i, 0 ≤ R₀ i) (i j : ℕ) :
    ‖S j-S i‖ ≤ R₀ i+R₀ j+
      |variation (score S R₀) j - variation (score S R₀) i| := by
  have A (m n : ℕ) (h : m < n) :
      ‖S n-S m‖ ≤ R₀ m+R₀ n+
        |variation (score S R₀) n - variation (score S R₀) m| := by
    have Q := (charge (score S R₀) h).trans (le_abs_self _)
    exact sub_le_iff_le_add'.mp Q
  rcases lt_trichotomy i j with h|rfl|h
  · exact A _ _ h
  · simp only [sub_self,norm_zero,abs_zero,add_zero]
    exact add_nonneg (p _) (p _)
  rw [norm_sub_rev,add_comm (R₀ i) (R₀ j),abs_sub_comm]
  exact A _ _ h

public theorem selection (S : ℕ → ℂ) (p : ∀ i, 0 ≤ R₀ i) :
    ∃ f : ℕ → ℂ, (∀ i, ‖S i-f i‖ ≤ 2*R₀ i) ∧
      ∀ i, ‖f (i+1)-f i‖ ≤
        2*(variation (score S R₀) (i+1) - variation (score S R₀) i) := by
  obtain ⟨f,K,H⟩ := complex (increments S p)
  refine ⟨f,K,fun i ↦ ?_⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr (mono (score S R₀) (Nat.le_succ i)))] using H i (i+1)

/-- Every path through the prescribed disks pays at least the
disjoint-interval bound. Only the finite prefix being tested matters. -/
public theorem comparison (H : ∀ i ≤ n, ‖S₀ i-Y₀ i‖ ≤ R₀ i)
    (D : ∀ i < n, ‖Y₀ (i+1)-Y₀ i‖ ≤ V₀ (i+1)-V₀ i) :
    variation (score S₀ R₀) n ≤ V₀ n - V₀ 0 := by
  have A : Monotone (fun i ↦ V₀ (min i n)) := by
    apply monotone_nat_of_le_succ
    intro i
    rcases lt_or_ge i n with k|k
    · rw [min_eq_left k.le,min_eq_left k]
      exact sub_nonneg.mp ((norm_nonneg _).trans (D i k))
    rw [min_eq_right k,min_eq_right (k.trans (Nat.le_succ _))]
  have B (i j) (p : i ≤ j) (q : j ≤ n) : ‖Y₀ j-Y₀ i‖ ≤ V₀ j-V₀ i := by
    induction j, p using Nat.le_induction with
    | base => simp
    | succ l _ ih =>
      have T := norm_sub_le_norm_sub_add_norm_sub (Y₀ (l+1)) (Y₀ l) (Y₀ i)
      linarith only [T,ih (Nat.le_of_succ_le q),D l q]
  have C : V₀ (min n n) - V₀ (min 0 n) = V₀ n - V₀ 0 := by simp
  rw [← C]
  apply upper
  intro I P
  apply disjoint_sum P A
  intro t h
  obtain ⟨y,z⟩ := P.bounds _ h
  rw [min_eq_left z,min_eq_left (y.le.trans z)]
  unfold score
  have K := norm_sub_le_norm_sub_add_norm_sub (S₀ t.2) (Y₀ t.2) (S₀ t.1)
  have J := norm_sub_le_norm_sub_add_norm_sub (Y₀ t.2) (Y₀ t.1) (S₀ t.1)
  rw [norm_sub_rev (Y₀ t.1) (S₀ t.1)] at J
  linarith only [K,J,H _ z,H _ (y.le.trans z),B _ _ y.le z]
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
