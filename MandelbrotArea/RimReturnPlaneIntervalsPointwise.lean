module

public import MandelbrotArea.RimReturnPlaneIntervalsBlock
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
# Uniform defects and individual interval bounds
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

/-- Uniform errors correspond to one inequality for every interval
starting after the fixed initial vertex. -/
@[expose] public def Individual (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ i j : ℕ, i ≤ j →
    signed c (i+1,j+1) ≤ M*ends c (i+1,j+1)+ε*mass c (i+1,j+1)

public lemma change (s : InfiniteReturns c) (Y : ℕ → ℂ) (i : ℕ) :
    ‖recover c Y (i+2)-recover c Y (i+1)‖ = miss c Y i * ‖dyn c (i+1)‖⁻¹ := by
  have A := step s (recover c Y) i
  rw [inverse s] at A
  exact A.symm

public lemma individual (s : InfiniteReturns c) (h : Approximate c) : Individual c := by
  intro ε e
  obtain ⟨M,m,Y,P,Q⟩ := h ε e
  refine ⟨M,m,?_⟩
  intro i j I
  have A : ‖recover c Y (j+1)-recover c Y (i+1)‖ ≤
      ε*(weights c j-weights c i) := by
    induction j, I using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (recover c Y (j+1)) _).trans
      rw [change s,weights_step]
      linarith only [ih,mul_le_mul_of_nonneg_right (Q j)
        (show 0 ≤ ‖dyn c (j+1)‖⁻¹ by positivity)]
  change ‖partialSum c (j+1)-partialSum c (i+1)‖ ≤
    M*(endpoint c (i+1)+endpoint c (j+1))+ε*(weights c j-weights c i)
  have W l := recover_bound (Y₀:=Y) (c:=c) (n:=l) (fun k _ ↦ P k) (l+1) le_rfl
  have K := norm_sub_le_norm_sub_add_norm_sub (partialSum c (j+1)) (recover c Y (j+1))
    (partialSum c (i+1))
  have J := norm_sub_le_norm_sub_add_norm_sub (recover c Y (j+1)) (recover c Y (i+1))
    (partialSum c (i+1))
  rw [norm_sub_rev (recover c Y (i+1)) (partialSum c (i+1))] at J
  linarith only [A,W i,W j,K,J]

public lemma ordered_to_all (m : 0 ≤ ε)
    (h : ∀ i j : ℕ, i ≤ j →
      signed c (i+1,j+1) ≤ M*ends c (i+1,j+1)+ε*mass c (i+1,j+1)) :
    ∀ i j, ‖partialSum c (j+1) - partialSum c (i+1)‖ ≤
      M*endpoint c (i+1)+M*endpoint c (j+1)+|ε*weights c j-ε*weights c i| := by
  have A (i j : ℕ) (I : i ≤ j) :
      ‖partialSum c (j+1) - partialSum c (i+1)‖ ≤
      M*endpoint c (i+1)+M*endpoint c (j+1)+|ε*weights c j-ε*weights c i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (weights_mono c I) m)),
      ← mul_sub,← mul_add]
    exact h i j I
  intro i j
  rcases le_total i j with I|I
  · exact A _ _ I
  rw [abs_sub_comm,norm_sub_rev,add_comm (M*endpoint c (i+1)) (M*endpoint c (j+1))]
  exact A _ _ I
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
