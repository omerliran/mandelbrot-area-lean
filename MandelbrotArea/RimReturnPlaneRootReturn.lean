module

public import MandelbrotArea.RimReturnPlaneRootBoth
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
# Excluding all positive visits before the landing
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- A precritical point is uniformly separated from all its own
positive iterates up to and including its landing. Only a single
power of the landing derivative is lost. -/
public theorem before (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x : ℂ} {k i j : ℕ} {L : ℝ},
      InfiniteReturns c → Shielded c k B → j ≤ k+1 →
      (quad c)^[j] x = 0 → ‖mulAt c x j‖ ≤ L → 0 < i → i ≤ j →
      δ*‖critical k c‖ ≤ L*dist ((quad c)^[i] x) x := by
  have p := one_pos.trans_le b
  have v := one_pos.trans_le scale_one
  let d := Real.sqrt (1/(B*scaleCost))
  have d₀ : 0 < d := by unfold d; positivity
  refine ⟨d/8,by positivity,?_⟩
  intro c x k i j L s h J w e y I
  have u := norm_pos_iff.mpr (s.no_center k)
  have H (n) (z : n < j) : d*‖critical k c‖ ≤ ‖critical n c‖ :=
    floor s p (protects h le_rfl) (by omega)
  by_contra! V
  obtain ⟨g,_⟩ := inflate w e (mul_pos d₀ u) H
    (y:=(quad c)^[i] x) (by linarith only [V])
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.ne'
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,w,iterate_succ_apply,quad,
    zero_pow (by decide),zero_add,← critical_eq] at g
  exact (H i I).not_gt (g.trans (half_lt_self (mul_pos d₀ u)))

/-- No positive visits in the enlarged comparison disk. -/
public lemma no_look (e : (quad c)^[j] x = 0)
    (H : ∀ i : ℕ, 0 < i → i ≤ j → 1025*d ≤ dist ((quad c)^[i] x) x)
    (m : y ∈ closedBall x d) (n : ℕ) : (look c y x n d).card ≤ 0 := by
  apply Nat.le_of_eq
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro i a
  obtain ⟨_,z,Q,W⟩ := Finset.mem_filter.mp a
  have R := H i z (le_of_not_gt fun l ↦ W _ l e)
  linarith only [R,mem_ball.mp Q,mem_closedBall.mp m,dist_triangle ((quad c)^[i] x) y x]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
