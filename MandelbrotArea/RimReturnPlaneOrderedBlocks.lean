module

public import MandelbrotArea.RimReturnPlaneOrderedActual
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
# A translated block bound at all clear points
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

/-- At regular target positions the count of comparable derivatives
in any translated block of k+1 consecutive indices is bounded.
The block can start arbitrarily far along the critical orbit. -/
public theorem block_cap [l.NeBot] (s : InfiniteReturns c)
    (h : ∀ᶠ i in l, Shielded c (κ₀ i) B) (g : o ∈ Reach.clear l c κ₀) :
    ∃ r : ℝ, ∃ M : ℕ, 0 < r ∧ ∀ᶠ i in l, ∀ α d : ℝ, d ≤ r → ∀ j : ℕ,
      ∀ I ⊆ actual c (critical (κ₀ i) c) o d α j,
        (∀ a ∈ I, ∀ b ∈ I, b-a ≤ κ₀ i) → I.card ≤ M := by
  obtain ⟨δ,e,Y⟩ := g
  have S := Y.exists.choose_spec.1
  have v := e.trans_le S
  let b := max 1 (‖o‖^2*B)
  let A := δ/‖o‖
  have p : 0 < A := div_pos e v
  obtain ⟨ε,q,X⟩ := WideFlat.no_return (show 1 ≤ b from le_max_left ..) p
    ((div_le_one v).mpr S)
  obtain ⟨M,F⟩ := WideFlat.packed q
  refine ⟨δ/1000000000,5*M,by positivity,?_⟩
  filter_upwards [h,Y] with i H K α d a j I J V
  let k := κ₀ i
  let u := critical k c
  have U : 0 < ‖u‖ := norm_pos_iff.mpr (s.no_center _)
  have D : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (s.nonzero _)
  have T : A*‖u*o‖ = δ*‖u‖ := by rw [norm_mul];unfold A;field_simp
  have C := X (m:=k) s (show 0 < ‖u*o‖ by rw [norm_mul];positivity) (by
    rintro z ⟨m,t,f⟩
    rw [norm_mul,mul_pow,mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H m (by omega) _ f) (sq_nonneg _))
  rw [T] at C
  apply F.annuli (mul_pos e U) (show 0 < ‖dyn c j‖/8 by positivity) _ C
  · intro x m
    have w : critical x c ∈ closedBall (u*o) (‖u‖*d) :=
      (Finset.mem_filter.mp (J m)).2.1
    linarith only [mem_closedBall.mp w,mul_le_mul_of_nonneg_left a U.le]
  · intro x m
    have w := (Finset.mem_filter.mp (J m)).2.2
    exact ⟨w.1.le,by norm_num;linarith only [w.2.1,D]⟩
  · exact fun x y w v ↦ Nat.lt_succ_of_le (V x y w v)
  intro x m
  have w := K.2 x (show x < κ₀ i + 1 by unfold k at m;omega)
  rw [Plane.shifted (s.no_center _),le_div_iff₀ U] at w
  exact w

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
