module

public import MandelbrotArea.ShapeVariation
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
Affine approximation to the dynamical derivative in parameter space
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def slope (H : ↑components) := quotient H (central H)

public lemma modulus (H : ↑components) : ‖slope H‖ = jac H := quotient_center H

@[expose] public def coord (H : ↑components) (x : ℂ) := (x - (central H).val) * slope H

public lemma distance (H : ↑components) (x : ℂ) :
    ‖coord H x‖ = dist x (central H).val * jac H := by
  rw [coord,norm_mul,← dist_eq_norm,modulus]

public lemma small (b : ‖coord H x‖ ≤ L) (t : 4*L ≤ R*jac H) :
    dist x (central H).val ≤ R/4 := by
  rw [distance] at b
  apply le_of_mul_le_mul_right _ (jac_pos H)
  linarith only [b,t]

public theorem linear (p : 0 < ε) (q : 0 < L) :
    ∃ B : ℝ, 2 ≤ B ∧ 4*L ≤ B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → ∀ x, ‖coord H x‖ ≤ L → ‖dyn x (period H)-coord H x‖ ≤ ε := by
  obtain ⟨K,k,u⟩ := lower
  let δ := min (ε/(2*L)) 1
  have o : 0 < δ := by unfold δ; positivity
  obtain ⟨B,y,v,b⟩ := threshold o q k
  refine ⟨B,y,v,?_⟩
  intro H R h r x t
  have m := positive h
  have g := jac_pos H
  have z := one_pos.trans_le k
  have a : AnalyticOnNhd ℂ (quotient H) (ball (central H).val R) :=
    fun w _ ↦ (dyn_analytic w (period H)).dslope
  have j : 1 < K*R*‖quotient H (central H)‖ := by
    rw [quotient_center,mul_assoc]
    exact (show 1 < R*jac H by linarith).trans_le (le_mul_of_one_le_left (by positivity) k)
  have d := small t (v.trans r)
  have i : 4 * Real.log (K*R*‖quotient H (central H)‖) * dist x (central H).val ≤ δ*R := by
    have l := Real.log_pos j
    rw [quotient_center,mul_assoc K] at l ⊢
    apply le_of_mul_le_mul_right _ g
    rw [mul_assoc (4 * Real.log _),← distance]
    exact (mul_le_mul_of_nonneg_left t (by positivity)).trans
      ((b _ r).trans_eq (by ring))
  have e := oscillation m (mul_pos z m) a (u h (y.trans r)) j o (min_le_right _ _)
    (by linarith : dist x (central H).val ≤ R/2) i
  have w : (x - (central H).val) * quotient H x = dyn x (period H) := by
    have s := sub_smul_dslope (atPeriod H) (central H).val x
    rwa [atPeriod_zero,sub_zero] at s
  rw [← w,coord,slope,← mul_sub,norm_mul,← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left e dist_nonneg).trans ?_
  rw [quotient_center]
  rw [distance] at t
  have g' : δ * (2*L) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  linarith only [g',mul_le_mul_of_nonneg_left t o.le]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
