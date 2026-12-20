module

public import MandelbrotArea.RimReturnPlaneOrderedMoveLast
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
# A derivative bound from the final visit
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
/-- If every point has many forward visits and one point in the
larger disk makes its last visit there, a large derivative forces
many earlier visits on the scale of the lift. -/
public lemma last_test (a : 0 < r) (b : 1024*r ≤ R) (e : r*‖x‖ ≤ R^2)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x (r/2))
    (v : g y ∈ closedBall x (r/2)) (m : w ∈ ball x (1024*(2*r)))
    (f : ∀ q : ℕ, 0 < q → ¬future c x w (2*r) q)
    (d : 10000 ≤ ‖deriv ((quad c)^[n]) (g y)‖) (k : ℕ) :
    (look c x (g w) k (2*r)) ⊆ insert n (prior c y (g y) n R) := by
  obtain ⟨_,h⟩ := move_last a b l j v m d
  intro i q
  obtain ⟨_,p,r₀,s⟩ := Finset.mem_filter.mp q
  rcases lt_trichotomy i n with u|rfl|u
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr u,p,same_prior a b e l j m u r₀⟩)
  · exact Finset.mem_insert_self ..
  exfalso
  apply f (i-n) (by omega)
  rw [← h]
  refine ⟨by rw [← iterate_add_apply,Nat.sub_add_cancel u.le];exact r₀,?_⟩
  intro j p
  rw [← iterate_add_apply]
  exact s _ (by omega)

public lemma last_bound (a : 0 < r) (b : 1024*r ≤ R) (e : r*‖x‖ ≤ R^2)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x (r/2))
    (v : g y ∈ closedBall x (r/2)) (m : w ∈ ball x (1024*(2*r)))
    (f : ∀ q : ℕ, 0 < q → ¬future c x w (2*r) q)
    (d : (prior c y (g y) n R).card ≤ N)
    (h : ∃ k : ℕ, ∀ z ∈ closedBall x r, N+1 < (look c x z k (2*r)).card) :
    ‖deriv ((quad c)^[n]) (g y)‖ < 10000 := by
  by_contra! q
  obtain ⟨k,H⟩ := h
  have S := Finset.card_le_card (last_test a b e l j v m f q k)
  have V := H _ (move_last a b l j v m q).1
  exact V.not_ge (S.trans ((Finset.card_insert_le ..).trans (Nat.succ_le_succ d)))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
