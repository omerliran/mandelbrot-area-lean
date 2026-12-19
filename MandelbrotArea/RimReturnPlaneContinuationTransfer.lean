module

public import MandelbrotArea.RimReturnPlaneContinuationDisk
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
# Local constancy on the clear domain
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- Near any liftable point the possibility of an identity limit is locally constant. -/
public lemma transfer (L : Ultrafilter ι) (s : InfiniteReturns c)
    (e : o ∈ places (L:Filter ι) c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball o r, ∀ y ∈ ball o r,
      IdentityAt (L:Filter ι) c κ₀ τ₁ x → IdentityAt (L:Filter ι) c κ₀ τ₁ y := by
  obtain ⟨d,p,f⟩ := e.2
  refine ⟨d/128,by positivity,?_⟩
  rintro x u y v ⟨r,a,b,m,G,g,t⟩
  have q := mem_ball.mp u
  have E : ∀ᶠ i in (L:Filter ι), ∃ H : ℂ → ℂ,
      let U := critical (κ₀ i) c
      Lift c H (U*x) (τ₁ i) (‖U‖*d) ∧ H (U*x) = G i (U*x) := by
    filter_upwards [g,f a m,(t x (mem_ball_self b)).eventually
      (ball_mem_nhds x (half_pos p))] with i z j K
    let U := critical (κ₀ i) c
    have n : U ≠ 0 := s.no_center _
    have N := norm_pos_iff.mpr n
    have Y := mem_ball.mp K
    rw [Plane.shifted n,div_lt_iff₀ N,mul_comm (d/2)] at Y
    have A : G i (U*x) ∈ closedBall (U*o) (‖U‖*d) := by
      apply mem_closedBall.mpr
      apply (dist_triangle _ (U*x) _).trans
      rw [dilate]
      apply (add_le_add_left Y.le _).trans
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) N.le
    have B : (quad c)^[τ₁ i] (G i (U*x)) ∈ closedBall (U*o) (‖U‖*d) := by
      rw [z.1.base,mem_closedBall,dilate]
      exact mul_le_mul_of_nonneg_left (by linarith) N.le
    have H := j _ _ z.1.pos A B z.2
    rw [z.1.base] at H
    exact H
  obtain ⟨H,J⟩ := select E
  have Z : y ∈ ball x (d/32) := mem_ball.mpr (by
    linarith [dist_triangle y o x,dist_comm o x,mem_ball.mp v])
  apply spread_disk L s (lt_min p b) p m (G₀:=H) _ _ Z
  swap
  · intro z k
    apply (t z (ball_subset_ball (min_le_right d r) k)).congr'
    filter_upwards [g,J] with i F T
    have j := norm_pos_iff.mpr (s.no_center (κ₀ i))
    have A := agree (mul_pos j (lt_min p b))
      (mul_le_mul_of_nonneg_left (min_le_right d r) j.le)
      (mul_le_mul_of_nonneg_left (min_le_left d r) j.le) F.1 T.1 T.2.symm
    exact congrArg (· / critical (κ₀ i) c) (A (expand (s.no_center _) k))
  filter_upwards [g,J] with i F T
  exact ⟨T.1,by rw [T.2];exact F.2⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
