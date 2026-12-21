module

public import MandelbrotArea.RimReturnPlaneMassBefore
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

/-!
# Coverage by a test strictly within a collision interval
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

/-- Test a nearby center with only positive weights strictly between
two visits, and a bound on the extra mass before the first visit.
The center can have period as large as k+1. -/
public theorem between_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (v : 0 < L)
    (H : ∀ ε C : ℝ, 0 < ε → 1 ≤ C → ∃ T η M θ : ℝ,
      1 ≤ T ∧ 0 < η ∧ 1 ≤ M ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ k i j h n : ℕ, Shielded c k B ∧ Revisit c k i j T η δ ∧
        n ≤ k ∧ weights c k*proximity c n ≤ L*‖critical k c‖^2 ∧
        (∀ u < h, C*‖critical k c‖ < ‖critical u c‖) ∧
        weights c i ≤ weights c h+ε*weights c k ∧
        ∀ l : ℕ, i < l → l < j → l ≤ n →
          ∃ m ≤ k, ‖critical m c‖ ≤ M*‖critical k c‖ ∧ θ ≤ ‖dyn c (m+1)‖ ∧
            |weights c l-weights c m| ≤ ε*weights c k) : Ample c := by
  by_contra f
  obtain ⟨ε,C,e,r,F⟩ := delay b v
  obtain ⟨T,η,M,θ,t,p,a,q,G⟩ := H (ε/2) C (half_pos e) r
  obtain ⟨d,o,J⟩ := between s f b t p a q e
  obtain ⟨w,y,Y⟩ := endpoints s f b t p (half_pos e)
  obtain ⟨k,i,j,h,n,U,V,N,Z,Q,D,W⟩ := G _ (lt_min o y)
  let X := closest c n
  have R : period X-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  have E := V.first.le.trans V.last
  obtain ⟨l,I,B₁,B₂⟩ := F s U ((min_le_right h i).trans E) (R.trans N)
    (central_hit X).hit Z (fun m L₀ ↦ Q m (lt_of_lt_of_le L₀ (min_le_left ..)))
  rcases le_total i l with z|z
  · have A := J U (V.relax (min_le_left ..)) (n:=max i n) (max_le E N)
    have S : l ≤ max i n := B₁.trans (max_le_max (min_le_right ..) R)
    exact B₂.not_ge (A (fun u g q₀ m ↦ W u g q₀ (by omega)) l z S)
  have P := Y U (V.relax (min_le_right ..))
  have A : weights c i ≤ weights c l+ε/2*weights c k := by
    rcases le_total h i with h₀|h₀
    · rw [min_eq_left h₀] at I
      linarith only [D,weights_mono c I]
    rw [min_eq_right h₀] at I
    linarith only [weights_mono c I,mul_pos e (weights_pos c k)]
  have L₀ := norm_sub_norm_le (partialSum c (l+1)) (partialSum c (i+1))
  rw [norm_sub_rev] at L₀
  linarith only [A,B₂,P.1,L₀.trans (segment_mass c z)]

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
