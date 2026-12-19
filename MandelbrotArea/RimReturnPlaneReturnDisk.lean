module

public import MandelbrotArea.RimReturnPlaneFamily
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
# Pulling back a postcritical gap with bounded derivative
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
public lemma returns_entire (c : ℂ) (κ₀ ν₀ : ι → ℕ) (i : ι) :
    AnalyticOnNhd ℂ (returns c κ₀ ν₀ i) univ := by
  intro z _
  exact ((iterate_entire c (ν₀ i+1) _ (mem_univ _)).fun_comp
    (f:=fun z ↦ critical (κ₀ i) c*z) (analyticAt_const.mul analyticAt_id)).div_const

public lemma returns_deriv (s : InfiniteReturns c) (κ₀ ν₀ : ι → ℕ) (i : ι) (z : ℂ) :
    deriv (returns c κ₀ ν₀ i) z = mulAt c (critical (κ₀ i) c*z) (ν₀ i+1) := by
  let u := critical (κ₀ i) c
  have t : u ≠ 0 := s.no_center _
  have d := (((state c (u*z) (ν₀ i+1)).2.comp z
    ((hasDerivAt_id' z).const_mul u)).div_const u).deriv
  rw [mul_one,mul_div_cancel_right₀ _ t] at d
  exact d

public lemma scale_dist (u : ℂ) : dist (x/u) (y/u) = dist x y / ‖u‖ := by
  rw [dist_eq_norm,← sub_div,norm_div,dist_eq_norm]

public lemma return_disk (s : InfiniteReturns c) {i : ι} (h : ν₀ i ≤ κ₀ i)
    (p : 0 < r) (b : 0 < B) (j : ‖deriv (returns c κ₀ ν₀ i) z‖ ≤ B)
    (m : ∀ n ≤ κ₀ i, r ≤ dist (critical n c/critical (κ₀ i) c) (returns c κ₀ ν₀ i z))
    (e : x ∈ ball z (r/(4*B))) :
    dist (returns c κ₀ ν₀ i x) (returns c κ₀ ν₀ i z) < r := by
  let u := critical (κ₀ i) c
  have t : u ≠ 0 := s.no_center _
  have v := norm_pos_iff.mpr t
  let w := (quad c)^[ν₀ i+1] (u*z)
  have J (n : ℕ) (l : n < ν₀ i+1) : r*‖u‖ ≤ dist (critical n c) w := by
    rw [← le_div_iff₀ v,← scale_dist u]
    exact m n ((Nat.le_of_lt_succ l).trans h)
  obtain ⟨g,A,G⟩ := Visits.land (mul_pos p v)
    (show (quad c)^[ν₀ i+1] (u*z) = w from rfl) J
  have a := A.slope (mem_ball_self one_pos)
  rw [G,← returns_deriv s κ₀ ν₀ i] at a
  have E : u*x ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,G,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
    have e₁ := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp (mem_ball.mp e)
    have e₂ := mul_le_mul_of_nonneg_right j (norm_nonneg (deriv g 0))
    apply (mul_lt_mul_iff_left₀ b).mp
    linarith only [mul_lt_mul_of_pos_left e₁ v,a,e₂]
  obtain ⟨y,k,l⟩ := koebe_quarter A.ana A.inj E
  have L := mem_ball.mp (coord_at A k).1
  rw [l] at L
  exact (scale_dist u).trans_lt ((div_lt_iff₀ v).mpr L)

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
