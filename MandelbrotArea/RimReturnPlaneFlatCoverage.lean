module

public import MandelbrotArea.RimReturnPlaneFlatQuadratic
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
# Coverage tests without a relative velocity condition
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

/-- A coverage test for any strong pair. It only measures the change
of the logarithmic rate across the gap. -/
public theorem rate_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < η) (q : 0 < r)
    (H : ∀ ε : ℝ, 0 < ε → ∃ k i j, Shielded c k B ∧ Revisit c k i j T η ε ∧
      r ≤ proximity c k*‖rate c i-rate c j‖) : Ample c := by
  by_contra h
  let a (n : ℕ) := (1:ℝ)/(n+1:ℝ)
  choose k i j S Q W using fun n ↦ H (a n) (by unfold a; positivity)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have u : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have V := all_rates (κ₀:=k) (I₀:=i) (J₁:=j) L s h b t p
    (fun _ y ↦ (u.eventually (ge_mem_nhds y)).mono fun n f ↦ ⟨S n,(Q n).relax f⟩)
  exact q.not_ge (ge_of_tendsto V (Eventually.of_forall W))

/-- The test index may lie anywhere in the prefix. Large positions and
weak derivatives are allowed at the indicated logarithmic cost. -/
public theorem full_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < η) (v : 1 < A) (q : 0 < r)
    (H : ∀ ε : ℝ, 0 < ε → ∃ k i j, Shielded c k B ∧ Revisit c k i j T η ε ∧
      A*‖dyn c i‖ ≤ ‖dyn c j‖ ∧
      ∃ n ≤ k, ∃ K : ℝ, 1 ≤ K ∧ ‖Moment.point c k n‖ ≤ K ∧
        (r*(1+Real.log K) ≤ proximity c k * ‖velocity c n - velocity c k‖ ∨
          ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ‖dyn c (n+1)‖ ∧
            r*(1+Real.log K+Real.log (1/θ)) ≤ proximity c k * ‖rate c n‖)) :
    Ample c := by
  by_contra h
  obtain ⟨δ,d,F⟩ := expanding_small s h b t p v (half_pos q)
  obtain ⟨k,i,j,S,W,Y,n,l,K,g,x,E⟩ := H δ d
  have U := F S W Y
  have V := Real.log_nonneg g
  rcases E with D|⟨θ,z,z₀,z₁,D⟩
  · exact (mul_lt_mul_of_pos_right (half_lt_self q) (by positivity : 0 < 1+Real.log K)).not_ge
      (D.trans (U.velocity_bound s l g x))
  have G := U.rate_bound s l g x z z₁
  rw [min_eq_right z₀] at G
  have J := Real.log_nonneg (show 1 ≤ 1/θ by rwa [le_div_iff₀ z,one_mul])
  exact (mul_lt_mul_of_pos_right (half_lt_self q)
    (by positivity : 0 < 1+Real.log K+Real.log (1/θ))).not_ge (D.trans G)

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
