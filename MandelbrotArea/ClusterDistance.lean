module

public import MandelbrotArea.ClusterMinimum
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
# Comparing the analytic factors in both directions

The logarithmic cost is paid on the full radius. The desired change
can be chosen independently of the number of factors.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


public theorem shift (p : 0 < R) (b : 0 < B) (a : 1 < B*C)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ x ∈ ball c R, 1 ≤ B * ‖f x‖)
    (v : ‖f c‖ ≤ C) (m : z ∈ ball c R)
    (t : 2 * Real.log (B*C) * dist c z ≤ A*(R-dist c z)) :
    ‖f z‖ ≤ Real.exp A * ‖f c‖ := by
  have l (x) (d : x ∈ ball c R) : 0 < ‖f x‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h x d)) b.le
  obtain ⟨g,j,_,e⟩ := u.exists_log fun x d ↦ norm_pos_iff.mp (l x d)
  have w : c ∈ ball c R := mem_ball_self p
  have d (x) (y : x ∈ ball c R) : Real.log ‖f x‖ = (g x).re := by
    rw [e _ y,Complex.norm_exp,Real.log_exp]
  have r : AnalyticOnNhd ℂ (fun x ↦ g c - g x) (ball c R) :=
    fun x y ↦ analyticAt_const.sub (j x y)
  have k := from_real p (Real.log_pos a) r (sub_self _) (by
    intro x y
    have h₀ := Real.log_nonneg (h x y)
    have h₁ := Real.log_le_log (mul_pos b (l c w)) (mul_le_mul_of_nonneg_left v b.le)
    rw [Real.log_mul b.ne' (l _ y).ne',d _ y] at h₀
    rw [Real.log_mul b.ne' (l _ w).ne',d _ w] at h₁
    rw [Complex.sub_re]
    linarith) m
  have q : dist c z < R := by rwa [dist_comm,← mem_ball]
  have i := k.trans ((div_le_iff₀ (sub_pos.mpr q)).mpr t)
  have y := (Complex.abs_re_le_norm (g c - g z)).trans i
  rw [Complex.sub_re,abs_le] at y
  rw [e _ w,e _ m,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  linarith

@[expose] public def Budget (C L : ℝ) (n : ℕ) (I : Finset (↑components)) (k : ℕ) :=
  2 * Real.log (cost L n I * C) ≤ k * (L - 2)

public lemma change (h : Budget C L n I k) (b : 1 < cost L n I * C)
    (a : 2 < L) (p : 0 < r) (d : dist x y = r)
    (v : ball x (L*r-r) ⊆ ball c (L*r)) (u : ∀ z, AnalyticAt ℂ g z)
    (m : ∀ z ∈ ball c (L*r), 1 ≤ cost L n I * ‖g z‖) (j : ‖g x‖ ≤ C) :
    ‖g y‖ ≤ Real.exp 1 ^ k * ‖g x‖ := by
  have l : r < L*r-r := by linarith only [mul_lt_mul_of_pos_right a p]
  have e : 0 < L := by linarith
  rw [← Real.exp_nat_mul, mul_one]
  refine shift (p.trans l) (show 0 < cost L n I by unfold cost; positivity) b
    (fun z _ ↦ u z) (fun z w ↦ m z (v w)) j (by rwa [mem_ball,dist_comm,d]) ?_
  rw [d]
  unfold Budget at h
  linarith only [mul_le_mul_of_nonneg_right h p.le]

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
