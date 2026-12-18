module

public import MandelbrotArea.ClusterDistance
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
# Two comparisons relative to the same group of centers

The last incomplete circuit may itself encounter earlier centers.
The quotient for its derivative uses exactly those factors again with
their own multiplicities.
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

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


open scoped Classical

public structure Fit (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) (I : Finset (↑components))
    (L : ℝ) (order : ℕ) : Prop where
  period_le : period H ≤ n
  mem : H ∈ I
  outer : Outer c (dist c (central H).val) I
  contains : Contains c H n (L*dist c (central H).val) I
  large : 2 < L
  budget : Budget C L n I order

namespace Fit
variable (u : Fit c C n H I L k) (a : 1 ≤ C) (s : c ∉ attracting)

include u a in
public lemma cost_large : 1 < cost L n I * C := by
  have t := u.large
  have h := (period_pos H).trans_le u.period_le
  have d : 1 ≤ (16*L)^mass n I := one_le_pow₀ (by linarith)
  have y : 1 < ((n:ℝ)+1)^3 :=
    one_lt_pow₀ (by simpa using h) (by decide)
  exact one_lt_mul_of_lt_of_le (one_lt_mul_of_le_of_lt d y) a

include u a s in
public lemma upper (v : ‖dyn c n‖ ≤ C) :
    (dist c (central H).val * jac H)^(n/period H) * ‖dyn (central H) (n%period H)‖ ≤
      ‖block c n (I.erase H) (central H)‖ * (Real.exp 1 ^ k * ‖dyn c n‖) := by
  obtain ⟨g,q,e⟩ := remove s n I
  have r := remainder (n:=n) (H:=H) (I:=I.erase H) s (Finset.notMem_erase H I) q
    (by rwa [Finset.insert_erase u.mem])
  have j := e c
  rw [block_base s,one_mul] at j
  have d := center_dist_pos s H
  have m := change (x:=c) (y:=(central H).val) u.budget (u.cost_large a) u.large d rfl
    (ball_subset_ball (sub_le_self _ d.le)) q (fun _ h ↦ minimum u.contains u.outer
      u.mem s u.period_le (by linarith only [u.large]) le_rfl q e h) (by rwa [← j])
  rw [← r,j]
  exact mul_le_mul_of_nonneg_left m (norm_nonneg _)

include u a s in
public lemma lower (v : Low c C n) (j : i < period H) :
    ‖block c i (I.erase H) (central H)‖ * ‖dyn c n‖ ≤
      C * Real.exp 1 ^ k * ‖dyn (central H) i‖ := by
  obtain ⟨g,q,e⟩ := remove s i I
  have r := e (central H).val
  rw [block,← Finset.mul_prod_erase I _ u.mem,piece,Nat.div_eq_of_lt j,pow_zero,one_mul]
    at r
  have f := e c
  rw [block_base s,one_mul] at f
  have d := center_dist_pos s H
  have h := one_pos.trans_le a
  have k : ‖dyn c n‖ ≤ C * Real.exp 1 ^ k * ‖g (central H)‖ := by
    by_cases b : ‖g (central H)‖ ≤ C
    · have w := change (c:=c) (x:=(central H).val) (y:=c) u.budget (u.cost_large a)
        u.large d (dist_comm _ _) (by
          intro z hz
          have l := mem_ball.mp hz
          rw [mem_ball]
          apply (dist_triangle _ (central H).val _).trans_lt
          rw [dist_comm _ c]
          linarith only [l]) q (fun _ t ↦ minimum u.contains u.outer u.mem s u.period_le
            (by linarith only [u.large]) (j.le.trans u.period_le) q e t) b
      rw [mul_assoc]
      exact (v i (j.le.trans u.period_le)).trans
        (mul_le_mul_of_nonneg_left (by rwa [f]) h.le)
    have w : 1 ≤ C * Real.exp 1 ^ k := one_le_mul_of_one_le_of_one_le a
      (one_le_pow₀ (Real.one_le_exp (by norm_num)))
    exact v.bounded.trans ((le_of_not_ge b).trans (le_mul_of_one_le_left (norm_nonneg _) w))
  rw [r,norm_mul,mul_left_comm (C * _)]
  exact mul_le_mul_of_nonneg_left k (norm_nonneg _)

end Fit

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
