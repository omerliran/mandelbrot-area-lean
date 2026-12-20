module

public import MandelbrotArea.RimReturnPlaneOrderedMarks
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

/-!
# Charging inverse cuts with no forward orbit restriction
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

public theorem independent (b : 1 ≤ B) (a : 0 < α) (e : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {c y z : ℂ} {k n : ℕ} {R : ℝ} {I : Finset ℕ}
        {G : ℕ → ℂ → ℂ} {V : ℕ → ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → 1024*R ≤ ‖y‖ →
      (∀ j < n, α*‖critical k c‖ ≤ ‖(quad c)^[j] z‖) →
      (∀ i : ℕ, critical i c ∈ ball y (1024*R) → After c k A i) →
      (∀ i ∈ I, Encounter c y z n R i (G i) (V i)) → clear_gaps c y z n R I →
      ∑ i ∈ I, Univalent.Punctured.loss (V i) ≤ ε := by
  obtain ⟨K,r,T⟩ := packing (sq_pos_of_pos a) e
    (by linarith only [b] : 1 ≤ 2*B) (by norm_num : (0:ℝ) < 10^122)
  refine ⟨max K (2*B),r.trans (le_max_left ..),?_⟩
  intro c y z k n R I G V s h v p g l H u
  rcases I.eq_empty_or_nonempty with rfl|m
  · simpa using e.le
  obtain ⟨j,M,J,x,f,D⟩ := l _ (H _ (I.min'_mem m)).post
  obtain ⟨q,i,a₁,t,w,Y⟩ := pair_distance s b h (le_max_right ..) D
  have o : K*dist x c < ‖critical k c‖^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg).trans_lt D
  have Q := setup_sequence v p f t
    (fun i (m₀ : i ∈ I) ↦ J.trans (I.min'_le _ m₀)) (a₁.trans M.le) H u
  exact T (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center _))) o w Y (region_open c y x q R)
    (base_mem s v f t) ⟨3+2*‖c‖+‖y‖+1024*R,by positivity,sdiff_subset⟩
    (fun t ↦ t.2 (by simp)) (fun t ↦ t.2 (by simp)) Q
    (fun i m₀ ↦ mark_lower (H i m₀) a g)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
