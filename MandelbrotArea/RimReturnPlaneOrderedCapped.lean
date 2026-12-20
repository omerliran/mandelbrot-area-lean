module

public import MandelbrotArea.RimReturnPlaneOrderedRepetition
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
# From derivative caps to bounded inverse charts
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

/-- A bound for every close return with at most N intermediate
visits to the large disk. -/
@[expose] public def Capped (c u o : ℂ) (R d A : ℝ) (N : ℕ) :=
  ∀ z y : ℂ, ∀ n : ℕ, 0 < n → (quad c)^[n] z = y →
    z ∈ closedBall (u*o) (‖u‖*d) → y ∈ closedBall (u*o) (‖u‖*d) →
    Avoid c u z n A → (prior c y z n (‖u‖*R)).card ≤ N →
    ‖deriv ((quad c)^[n]) z‖ < 10000 ∧
      ∃ G, Lift c G y n (250*(‖u‖*R)) ∧ G y = z

public lemma Capped.chart (p : 0 < R) (v : u ≠ 0) (t : 0 < n)
    (a : d ≤ R/128) (l : (quad c)^[n] z = y)
    (m : z ∈ closedBall (u*o) (‖u‖*d)) (w : y ∈ closedBall (u*o) (‖u‖*d))
    (h : Capped c u o R d A N)
    (j : Avoid c u z n A) (b : (prior c y z n (‖u‖*R)).card ≤ N) :
    ∃ F, Safe c u o R (size o R) (A/2) n F := by
  obtain ⟨E,G,L,B⟩ := h _ _ _ t l m w j b
  have P := norm_pos_iff.mpr v
  have Z (x : ℂ) (y : x ∈ closedBall (u*o) (‖u‖*d)) : dist (x/u) o ≤ R := by
    rw [Plane.shifted v,div_le_iff₀ P,mul_comm R]
    exact (mem_closedBall.mp y).trans (mul_le_mul_of_nonneg_left (by linarith only [a,p]) P.le)
  have H : Lift c G (u*(y/u)) n (‖u‖*(2*R)) := by
    rw [mul_div_cancel₀ _ v]
    apply recenter L (by positivity)
    rw [dist_self,add_zero]
    linarith only [mul_pos P p]
  have Y : dist (y/u) o ≤ R/128 := by
    rw [Plane.shifted v,div_le_iff₀ P,mul_comm (R/128)]
    exact (mem_closedBall.mp w).trans (mul_le_mul_of_nonneg_left a P.le)
  obtain ⟨F,T,_⟩ := safe_of_landing v p t Y (Z z m) H
    (by rwa [mul_div_cancel₀ _ v,mul_div_cancel₀ _ v])
    (by rw [mul_div_cancel₀ _ v]; linarith only [E])
    (A:=A) (by rwa [mul_div_cancel₀ _ v])
  exact ⟨F,T⟩

public lemma Capped.shrink (h : Capped c u o R d A N) (v : δ ≤ d) :
    Capped c u o R δ A N := by
  have t := closedBall_subset_closedBall (x:=u*o) (mul_le_mul_of_nonneg_left v (norm_nonneg u))
  intro z y n n₀ f j w
  exact h z y n n₀ f (t j) (t w)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
