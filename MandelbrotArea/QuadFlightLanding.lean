module

public import MandelbrotArea.QuadFlightWitness
public import MandelbrotArea.ShapeQuadratic
public import MandelbrotArea.DeepTrap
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
# First returns of a deep orbit on a disk away from the origin
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
public lemma backward (e : ‖c‖ ≤ 2) (l : i ≤ p) (h : ‖(quad c)^[p] z‖ < 4) :
    ‖(quad c)^[i] z‖ < 4 := by
  induction p, l using Nat.le_induction with
  | base => exact h
  | succ p l ih =>
    apply ih
    rw [iterate_succ_apply',quad] at h
    have v := norm_sub_norm_le (((quad c)^[p] z)^2) (-c)
    rw [norm_pow,sub_neg_eq_add,norm_neg] at v
    nlinarith only [v,h,e]

public lemma injective (c : ℂ) (h : r ≤ ‖x‖) : InjOn (quad c) (ball x r) := by
  intro z y w t e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel e : z^2 = w^2) with k|k
  · exact k
  subst z
  rw [mem_ball,dist_eq_norm] at y t
  have l := norm_add_le (-w-x) (w-x)
  rw [show -w-x+(w-x) = -(2*x) by ring,norm_neg,norm_mul,Complex.norm_two] at l
  linarith only [l,y,t,h]

public theorem tower (e : ‖c‖ ≤ 2) (h : DeepLanding c n R B) (t : B ≤ 1)
    (j : r ≤ ‖x‖) (v : MapsTo (quad c) (ball x r) (closedBall c R)) :
    Tower c (n+1) (ball x r) := by
  have k (z) (m : z ∈ ball x r) : ‖(quad c)^[n+1] z‖ ≤ 3*B := by
    rw [iterate_succ_apply]
    exact h.nearby (v m)
  refine ⟨measurableSet_ball,?_,?_,?_⟩
  · rw [iterate_succ]
    exact (h.injective le_rfl).comp (injective c j)
      (v.mono_right (closedBall_subset_ball (by linarith only [h.radius])))
  · rintro i l _ ⟨z,m,rfl⟩
    exact mem_ball_zero_iff.mpr (backward e l (by linarith only [k z m,t]))
  rintro (_|i) u l
  · omega
  apply disjoint_left.mpr
  rintro _ ⟨z,m,rfl⟩ ⟨y,s,a⟩
  have w := k y s
  rw [a,iterate_succ_apply] at w
  linarith only [w,h.prior (Nat.lt_of_succ_lt_succ l) (v m),h.width]

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
