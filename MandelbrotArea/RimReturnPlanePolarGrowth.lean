module

public import MandelbrotArea.RimReturnPlanePolarMask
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
# Growth of a clearing polynomial inside a disk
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public lemma far (p : 0 < M) (v : z ∈ patch c k M) (w : x ∈ localPoles c k y r) :
    1 ≤ M*dist z x := by
  rw [mul_comm,← div_le_iff₀ p,dist_comm]
  obtain h|h := Finset.mem_insert.mp w
  · rw [h,dist_zero_left]
    exact v.2.1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact v.2.2 i (Nat.lt_succ_of_le (mem_visits.mp hi).1)

public lemma avoids (p : 0 < M) (v : z ∈ patch c k M) (x : ℂ) (r : ℝ) :
    z ∉ localPoles c k x r := by
  intro w
  have u := far p v w
  rw [dist_self,mul_zero] at u
  exact zero_lt_one.not_ge u

public lemma positive (e : z ∉ A₀) : 0 < ‖mask A₀ z‖ := by
  rw [norm_pos_iff,mask,Finset.prod_ne_zero_iff]
  exact fun _ m ↦ pow_ne_zero 2 (sub_ne_zero.mpr (fun f ↦ e (f.symm ▸ m)))

public lemma compare (h : A₀.card ≤ N) (u : z ∈ closedBall x r)
    (f : w ∈ closedBall x r) (p : 0 < M) (a : ∀ y ∈ A₀, 1 ≤ M * dist z y) :
    ‖mask A₀ w‖ ≤ ((1+2*r*M)^2)^N*‖mask A₀ z‖ := by
  have b : 0 ≤ r := (dist_nonneg (x:=z) (y:=x)).trans (mem_closedBall.mp u)
  have l : 1 ≤ 1+2*r*M := le_add_of_nonneg_right (by positivity)
  have q := pow_le_pow_right₀ (one_le_pow₀ l (n:=2)) h
  apply le_trans _ (mul_le_mul_of_nonneg_right q (norm_nonneg (mask A₀ z)))
  unfold mask
  rw [Complex.norm_prod,Complex.norm_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro y j
  rw [norm_pow,norm_pow,← mul_pow,← dist_eq_norm,← dist_eq_norm]
  apply pow_le_pow_left₀ dist_nonneg _ 2
  have J := mul_le_mul_of_nonneg_left (a y j) b
  linarith only [J,dist_triangle w z y,dist_triangle_right w z x,
    mem_closedBall.mp u,mem_closedBall.mp f]

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
