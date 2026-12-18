module

public import MandelbrotArea.SmallRecord
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Comparing dynamical derivatives along a marked chart
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


public lemma near_slope (a : Univalent.Sheet g) (m : ‖z‖ ≤ 1/64) :
    ‖deriv g 0‖ ≤ 2 * ‖deriv g z‖ ∧ ‖deriv g z‖ ≤ 2 * ‖deriv g 0‖ := by
  have l : ‖z‖ < 1 := by linarith
  have p := sub_pos.mpr l
  have u := (Univalent.recentered a.ana a.inj l).2
  have b := (le_div_iff₀ (by positivity : 0 < (1-‖z‖)^3)).mp
    (Univalent.derivative_upper a.ana a.inj l)
  have y : (1+‖z‖)^3 ≤ (65/64:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have t : (63/64:ℝ)^3 ≤ (1-‖z‖)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  constructor <;> linarith only [u,b,mul_le_mul_of_nonneg_right m (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_left y (norm_nonneg (deriv g z)),
    mul_le_mul_of_nonneg_left t (norm_nonneg (deriv g z)),norm_nonneg (deriv g z)]

public lemma Visit.inner_slope (a : Visit c R τ i f g v) (m : ‖z‖ ≤ 1/64) :
    64 * R ≤ ‖mulAt c (g z) i‖ * ‖deriv g 0‖ ∧
    ‖mulAt c (g z) i‖ * ‖deriv g 0‖ ≤ 4096 * R := by
  have h := a.chart.slope (mem_ball_zero_iff.mpr (show ‖z‖ < 1 by linarith))
  obtain ⟨p,q⟩ := near_slope a.chart.target m
  obtain ⟨r,s⟩ := near_slope a.chart.source m
  have b := origin_bound a.chart.target a.chart.bound a.chart.base
  constructor <;> linarith only [a.depth,b,h,p,q,
    mul_le_mul_of_nonneg_left r (norm_nonneg (mulAt c (g z) i)),
    mul_le_mul_of_nonneg_left s (norm_nonneg (mulAt c (g z) i))]

/-- The two indices i and j count all but one step of their respective suborbits. -/
public lemma Visit.split_slope (a : Visit c R τ i f g v) (o : n = i+(j+1))
    (d : R = 2*‖critical n c‖)
    (x : (quad c)^[n-i] c ∈ g '' ball 0 (1/64)) :
    64 * R^2 * ‖dyn c (j+1)‖ ≤ ‖dyn c (n+1)‖ * ‖deriv g 0‖ ∧
    ‖dyn c (n+1)‖ * ‖deriv g 0‖ ≤ 4096 * R^2 * ‖dyn c (j+1)‖ := by
  obtain ⟨z,m,e⟩ := x
  rw [o,Nat.add_sub_cancel_left] at e
  have t : dyn c n = mulAt c (g z) i * dyn c (j+1) := by
    rw [e,o]
    exact NeutralCycle.weight_add c c i (j+1)
  have r : 0 ≤ R := d.symm ▸ (by positivity : 0 ≤ 2*‖critical n c‖)
  obtain ⟨l,u⟩ := a.inner_slope (mem_ball_zero_iff.mp m).le
  have w : ‖dyn c (n+1)‖ = R * (‖mulAt c (g z) i‖ * ‖dyn c (j+1)‖) := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two,← d,t,norm_mul]
  rw [w]
  have q : 0 ≤ R * ‖dyn c (j+1)‖ := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l q,mul_le_mul_of_nonneg_left u q]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
