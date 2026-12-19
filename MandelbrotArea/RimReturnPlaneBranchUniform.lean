module

public import MandelbrotArea.RimReturnPlaneBranchSeparation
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
# A disk bound for a map with six totally ramified values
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
private lemma arithmetic {D Q : ℝ} (s₀ : 0 < s) (C₀ : 1 ≤ C) (d₀ : 0 ≤ d) (Q₀ : 0 < Q)
    (P₀ : 1 ≤ P) (E : P ≤ C*(1+d)) (I : d*(1+d)^5 ≤ C^5*Q)
    (V : s^2*D^2 ≤ 112*r^2*P*(d+d^2)) :
    s^3*(D^3/Q*P) ≤ (112*r^2*C)^3*C^12+1 := by
  have c := zero_lt_one.trans_le C₀
  have p := zero_lt_one.trans_le P₀
  have T : s^2*D^2 ≤ (112*r^2*C)*(d*(1+d)^2) := by
    apply V.trans
    have k := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left E (show 0 ≤ 112*r^2 by positivity))
      (show 0 ≤ d+d^2 by positivity)
    convert k using 1
    ring
  have U : d^3*(1+d)^8 ≤ (d*(1+d)^5)^2 := by
    have e : d ≤ (1+d)^2 := by nlinarith
    convert mul_le_mul_of_nonneg_left e (show 0 ≤ d^2*(1+d)^8 by positivity) using 1 <;> ring
  have B : (s^2*D^2)^3*P^2 ≤ (112*r^2*C)^3*C^12*Q^2 := by
    calc
      _ ≤ ((112*r^2*C)*(d*(1+d)^2))^3*(C*(1+d))^2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) T 3)
          (pow_le_pow_left₀ p.le E 2) (by positivity) (by positivity)
      _ = (112*r^2*C)^3*C^2*(d^3*(1+d)^8) := by ring
      _ ≤ (112*r^2*C)^3*C^2*(C^5*Q)^2 := mul_le_mul_of_nonneg_left
        (U.trans (pow_le_pow_left₀ (by positivity) I 2)) (by positivity)
      _ = _ := by ring
  have H : (s^3*(D^3/Q*P))^2 ≤ (112*r^2*C)^3*C^12 := by
    field_simp
    linarith only [B]
  linarith only [H,sq_nonneg (s^3*(D^3/Q*P)-1/2)]

public theorem uniform (l : Injective y₁) (p : 0 < r) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {g : ℂ → ℂ},
    AnalyticOnNhd ℂ g (closedBall c r) → (∀ z ∈ closedBall c r, RamifiedAt y₁ g z) →
    ∀ z ∈ closedBall c r, gap r c z^3 * mass y₁ g z ≤ A := by
  obtain ⟨C,q,d⟩ := separation l
  have C₀ := zero_lt_one.trans_le q
  let A := (112*r^2*C)^3*C^12+1
  have u : 0 < A := by unfold A; positivity
  refine ⟨A,u,?_⟩
  intro c g a w
  have e : ContinuousOn (fun z ↦ gap r c z^3 * mass y₁ g z) (closedBall c r) := by
    intro z m
    exact ((show ContinuousAt (fun z ↦ gap r c z^3) z by unfold gap; fun_prop).mul
      (mass_continuous l (a z m) (w z m))).continuousWithinAt
  obtain ⟨x,o,h⟩ := (isCompact_closedBall c r).exists_isMaxOn
    (nonempty_closedBall.mpr p.le) e
  intro z m
  apply (h m).trans
  by_cases t : 0 < gap r c x^3 * mass y₁ g x
  swap
  · exact (not_lt.mp t).trans u.le
  have v : x ∈ ball c r := by
    rw [mem_ball]
    by_contra! H
    have Z := le_antisymm (mem_closedBall.mp o) H
    rw [dist_eq_norm] at Z
    simp [gap,Z] at t
  have j := positive p v
  have f := pos_of_mul_pos_right t (pow_pos j 3).le
  obtain ⟨i,P,Q⟩ := d (g x)
  have K := maximum l (a x o) (w x o) j f
    (Eventually.mono (isOpen_ball.mem_nhds v) (fun _ e ↦ h (ball_subset_closedBall e))) i
  have D : 0 < ‖product y₁ (g x)‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr ((regular f).2 j))
  change gap r c x^3 * mass y₁ g x ≤ A
  rw [mass,quotient,norm_div,norm_pow]
  exact arithmetic j q (norm_nonneg _) D (factor_one _ _) P Q K

/-- A derivative bound at points with bounded image. At a marked value
this follows from the ramification assumption itself. -/
public theorem derivative (l : Injective y₁) (p : 0 < r) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {x : ℂ} {g : ℂ → ℂ},
    AnalyticOnNhd ℂ g (closedBall x r) → (∀ z ∈ closedBall x r, RamifiedAt y₁ g z) →
    ‖g x‖ ≤ T → ‖deriv g x‖ ≤ A := by
  obtain ⟨B,b,V⟩ := uniform l p
  obtain ⟨U,t,h⟩ := product_bound y₁ T
  let A := U*B/(r^2)^3
  have e : 0 < A := by unfold A; positivity
  refine ⟨A+1,by positivity,?_⟩
  intro x g j k u
  by_cases W : ∃ i, g x = y₁ i
  · obtain ⟨i,m⟩ := W
    rw [k _ (mem_closedBall_self p.le) i m,norm_zero]
    positivity
  push Not at W
  have d : 0 < ‖product y₁ (g x)‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (W i))
  have E := V j k x (mem_closedBall_self p.le)
  have M : gap r x x = r^2 := by simp [gap]
  rw [M,mass,quotient,norm_div,norm_pow] at E
  have I := (le_div_iff₀' (by positivity : 0 < (r^2)^3)).mpr E
  have J : ‖deriv g x‖^3 / ‖product y₁ (g x)‖ ≤ B / (r^2)^3 :=
    (le_mul_of_one_le_right (by positivity) (factor_one _ _)).trans I
  have R : ‖deriv g x‖^3 ≤ A := by
    rw [div_le_iff₀ d] at J
    unfold A
    linarith only [J,mul_le_mul_of_nonneg_right (h _ u)
      (show 0 ≤ B/(r^2)^3 by positivity),show U*B/(r^2)^3 = U*(B/(r^2)^3) by ring]
  by_cases q : ‖deriv g x‖ ≤ 1
  · linarith
  exact (le_self_pow₀ (not_le.mp q).le (by decide : (3:ℕ) ≠ 0)).trans
    (R.trans (le_add_of_nonneg_right one_pos.le))

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
