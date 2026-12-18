module

public import MandelbrotArea.SecondPass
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A linear derivative bound in the number of preimages of one
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

public lemma Omits.slope_at_base (h : Omits g a R) (d : 0 < R) (u : ‖g a‖ ≤ 1) :
    R*‖deriv g a‖ ≤ 12672 := by
  have t := Schottky.schottky h.ana d h.nz h.ne
  have p := norm_pos_iff.mpr (h.nz _ (mem_ball_self d))
  have k := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at k
  have v := mul_le_mul_of_nonneg_left k p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne',mul_one] at v
  rw [abs_of_nonpos (Real.log_nonpos p.le u)] at t
  linarith only [t,v,u]

public theorem Limited.slope (h : Limited f a R q) (d : 0 < R) (z : f a = 1) :
    R*‖deriv f a‖ ≤ 25344*‖turn q‖ := by
  have p := mem_ball_self (x:=a) d
  obtain ⟨j,l,g,u,t,e⟩ := h.lift p z
  have v := u.slope_at_base d t
  have m := (((u.ana _ p).differentiableAt.hasDerivAt.const_mul (2*turn j)).sub_const
    (turn j)).cexp
  have r := (m.congr_of_eventuallyEq
    (show f =ᶠ[𝓝 a] fun t ↦ Complex.exp (2*turn j*g t-turn j) from
      (isOpen_ball.eventually_mem p).mono e)).deriv
  rw [r,← e _ p,z,one_mul,norm_mul,norm_mul,Complex.norm_two]
  have w : ‖turn j‖ ≤ ‖turn q‖ := by
    rw [norm_turn,norm_turn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ l) (norm_nonneg _)
  linarith only [w,mul_le_mul_of_nonneg_right v (norm_nonneg (turn j))]

public lemma second_exact (s : Schottky.clear b R n) (u : Schottky.Pull b R n g)
    (v : x ∈ ball b R) (z : second n g x = 0) :
    ∃ H : ↑components, (central H).val = x ∧ period H = 2*(n+1) := by
  obtain ⟨y,j⟩ := second_zero u v z
  obtain ⟨H,rfl,d⟩ := LocalSize.hit y
  have w : n+1 < period H := by
    by_contra! k
    have a := period_pos H
    have m := (central_hit H).hit
    rcases (show period H-1 ≤ n by omega).eq_or_lt with e|e
    · exact j (e ▸ m)
    exact s _ v _ e m
  refine ⟨H,rfl,?_⟩
  obtain ⟨i,h⟩ := d
  rcases lt_trichotomy i 1 with l|l|l
  · rw [show i = 0 by omega,mul_zero] at h
    omega
  · rw [l,mul_one] at h
    omega
  have k := Nat.mul_le_mul_left (period H) (show 2 ≤ i by omega)
  omega

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
