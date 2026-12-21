module

public import MandelbrotArea.RimReturnPlaneAllowanceDisk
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
# Deduct the changes of a reference path before measuring discrepancies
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

/-- Discrepancy from any proposed path through the signed sums. -/
@[expose] public def gap (c : ℂ) (f : ℕ → ℂ) (i : ℕ) :=
  ‖partialSum c (i+1)-f (i+1)‖

@[expose] public def distance (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖f (i+1)-f i‖

public lemma distance_mono (f : ℕ → ℂ) : Monotone (distance f) :=
  fun _ _ l ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ ↦ norm_nonneg _)

public lemma distance_le (f : ℕ → ℂ) (I : i ≤ j) :
    ‖f j-f i‖ ≤ distance f j - distance f i := by
  induction j, I using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have A : distance f (j+1) = distance f j + ‖f (j+1)-f j‖ :=
      Finset.sum_range_succ ..
    rw [A]
    linarith only [ih,norm_sub_le_norm_sub_add_norm_sub (f (j+1)) (f j) (f i)]

public lemma lag_gap (c : ℂ) (e : Y₀ 0 = 0) (i : ℕ) :
    lag (gap c Y₀) i = ‖partialSum c i-Y₀ i‖ := by
  cases i with
  | zero => simp [partialSum,lag,e]
  | succ i => rw [lag,gap]

public lemma anchored (c : ℂ) (e : Y₀ 0 = 0) (A : Separate (n+1) I₂) :
    (∑ t ∈ I₂, signed c t) ≤ distance Y₀ (n+1) +
      ∑ t ∈ I₂, (lag (gap c Y₀) t.1 + lag (gap c Y₀) t.2) := by
  rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib]
  apply le_trans _ (sub_le_self _ (show 0 ≤ distance Y₀ 0 by simp [distance]))
  apply disjoint_sum A (distance_mono Y₀)
  intro t h
  rw [lag_gap c e,lag_gap c e,signed]
  have F := norm_sub_le_norm_sub_add_norm_sub (partialSum c t.2) (Y₀ t.2) (partialSum c t.1)
  have G := norm_sub_le_norm_sub_add_norm_sub (Y₀ t.2) (Y₀ t.1) (partialSum c t.1)
  rw [norm_sub_rev (Y₀ t.1) (partialSum c t.1)] at G
  linarith only [F,G,distance_le Y₀ (A.bounds t h).1.le]

public lemma anchor_control (c : ℂ) (e : Y₀ 0 = 0) (p : 0 < K)
    (v : distance Y₀ (n+1) ≤ K) :
    Controls c n K (fun i ↦ K⁻¹*gap c Y₀ i) := by
  intro I A
  apply (anchored c e A).trans
  simp only [lag_scale,← mul_add,← Finset.mul_sum]
  rw [mul_add,mul_one,mul_inv_cancel_left₀ p.ne']
  exact add_le_add v le_rfl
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
