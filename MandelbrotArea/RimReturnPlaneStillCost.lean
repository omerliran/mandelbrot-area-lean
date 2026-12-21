module

public import MandelbrotArea.RimReturnPlaneStillBound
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
# Weighted motion using the largest complex sum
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
namespace Still
open Revisit Pivot

/-- Cancellation in all the partial sums gives control at a larger
displacement than the absolute sum alone permits. T is a free cost. -/
public theorem signed_disk :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {n : ℕ} {r S T : ℝ},
      InfiniteReturns c → LastDisk.Clear c n r →
      InjOn ((quad c)^[n]) (ball c (4*r^2)) →
      (∀ j ≤ n, ‖partialSum c (j+1)‖ ≤ S) →
      K*weights c n*dist a c ≤ T*r^2 →
      K*S*dist a c*Real.exp T ≤ r^2 →
      ‖critical n a-critical n c‖ ≤ K*S*dist a c*Real.exp T*‖dyn c n‖ := by
  obtain ⟨K,q,F⟩ := RootFloor.two_bounds
  have p := one_pos.trans_le q
  refine ⟨16*K,by linarith only [q],?_⟩
  intro c a n r S T s U I h X Y
  rcases eq_or_ne c a with rfl|l
  · simp
  have A : 1 ≤ S := by simpa [partialSum,dyn,orbit] using h 0 (Nat.zero_le _)
  have t := one_pos.trans_le A
  have D := dist_pos.mpr l
  have v := sq_pos_of_pos U.pos
  obtain ⟨b,H,G⟩ := F s.exceptional_mem.2 U h
  rw [dist_comm a c] at X Y ⊢
  have M : 16*dist c a/r^2*(∑ i ∈ Finset.range (n+1), b i) ≤ T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ v]
    linarith only [X,mul_le_mul_of_nonneg_left H D.le]
  have L := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr M)
    (show 0 ≤ 4*(K*S*dist c a) by positivity)
  have N : S ≤ K*S := le_mul_of_one_le_left t.le q
  obtain ⟨w,Z,W⟩ := accumulated v (mul_pos p t) D
    (fun _ i ↦ (h _ i).trans N) G (by linarith only [L,Y])
  have B := norm_sub_norm_le (w-c) (partialSum c (n+1)*(a-c))
  rw [norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm a c] at B
  have E : dist w c ≤ 4*(K*S*dist c a)*Real.exp T := by
    linarith only [B,W,L,mul_le_mul_of_nonneg_right ((h n le_rfl).trans N) D.le,
      mul_pos (mul_pos p t) D]
  have J := (physical_growth ((iterate_entire c n).mono (subset_univ _)) I
    (z:=w) (by linarith only [E,Y,v])).1
  rw [Z,← critical_eq,dist_eq_norm,(state c c n).2.deriv] at J
  apply J.trans
  exact mul_le_mul_of_nonneg_right (by linarith only [E,dist_nonneg (x:=w) (y:=c)])
    (norm_nonneg _)
end Still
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
