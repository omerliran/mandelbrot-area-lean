module

public import MandelbrotArea.ClusterCoverage
public import MandelbrotArea.ExactTypes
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
# A sharp local bound including complete and incomplete circuits

Multiply the analytic quotient at a center by the numerator needed
to preserve its boundary modulus. This retains the full radius when
the center is near the edge of the parameter disk.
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

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


@[expose] public def flip (c a : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (R:ℂ)^2 - conj (a-c)*(z-c)

public lemma on_sphere (v : z ∈ sphere c R) :
    ‖flip c a R z‖ = R * dist z a := by
  have h := mem_sphere.mp v
  rw [dist_eq_norm] at h
  have e : flip c a R z = conj (z-a)*(z-c) := by
    have j := Complex.conj_mul' (z-c)
    rw [h] at j
    have d : z-a = (z-c)-(a-c) := by ring
    rw [d,map_sub,sub_mul,j,flip]
  rw [e,norm_mul,RCLike.norm_conj,h,dist_eq_norm,mul_comm]

public lemma at_center (v : a ∈ ball c R) :
    ‖flip c a R a‖ = R^2 - dist c a ^ 2 := by
  have h := mem_ball.mp v
  rw [flip,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,dist_comm,dist_eq_norm,Real.norm_of_nonneg]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
    (by rw [dist_eq_norm] at h; exact h.le) _)

public theorem orbit_bound (v : (central H).val ∈ ball c R)
    (u : ∀ z ∈ sphere c R, ‖dyn z n‖ ≤ B) :
    ((R^2-dist c (central H).val^2)*jac H)^(n/period H) *
      ‖dyn (central H) (n%period H)‖ ≤ R^(n/period H)*B := by
  let a := (central H).val
  let k := n/period H
  have p : 0 < R := dist_nonneg.trans_lt (mem_ball.mp v)
  obtain ⟨g,w,e,y⟩ := remove_cycles H n
  let h := fun z ↦ flip c a R z ^ k * g z
  have t : AnalyticOnNhd ℂ h (closure (ball c R)) := by
    intro z _
    have m : AnalyticAt ℂ (flip c a R) z :=
      analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    exact (m.fun_pow k).mul (w z)
  have r : ‖h a‖ ≤ R^k * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      t.differentiableOn.diffContOnCl ?_ (subset_closure v)
    intro z hz
    rw [frontier_ball _ p.ne'] at hz
    have l := mul_le_mul_of_nonneg_left (u z hz) (pow_nonneg p.le k)
    rw [e,norm_mul,norm_pow,← dist_eq_norm] at l
    unfold h
    rw [norm_mul,norm_pow,on_sphere hz,mul_pow,mul_assoc]
    exact l
  unfold h k a at r
  rw [norm_mul,norm_pow,at_center v,y,← mul_assoc,← mul_pow] at r
  exact r

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
