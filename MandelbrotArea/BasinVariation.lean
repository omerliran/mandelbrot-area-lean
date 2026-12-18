module

public import MandelbrotArea.RegularDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# All orders of variation near every center

The explicit estimates apply both to the normalized return and
to the entire vector of first derivatives of the intermediate visits
divided by the squared derivative at the end.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {a : ↑centers} {r s : ℝ}

public lemma in_radius (l : r < 1) (m : (dist c a.val + s)*((1+r)^2*unitScale a) < r)
    (t : z ∈ closedBall c s) :
    ∃ p : ℂ, Phase z p (index a) ∧ ‖mulAt z p (index a+1)‖ < r := by
  apply subdisk _ l
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((dist_triangle z c a.val).trans (by linarith [mem_closedBall.mp t]))
    (by have := scale_pos a; positivity)) m

public theorem width_variation (k : ℕ) (hs : 0 < s) (l : r < 1)
    (m : (dist c a.val + s)*((1+r)^2*unitScale a) < r) :
    (∑ i ∈ Finset.range (index a + 1), ‖iteratedDeriv k (width (index a) i) c‖^2) ≤
      ((k.factorial:ℝ) * (1/(1-r^2)^4) / s^k)^2 := by
  refine simultaneous (F := width (index a)) k hs (by have := sub_pos.mpr l; positivity) ?_ ?_
  · intro i _ z u
    obtain ⟨_,h,_⟩ := in_radius l m u
    exact h.width_analytic _
  · intro z u
    obtain ⟨_,h,t⟩ := in_radius l m (sphere_subset_closedBall u)
    exact h.width_bound t.le l

public theorem return_variation (k : ℕ) (hs : 0 < s) (l : r < 1)
    (m : (dist c a.val + s)*((1+r)^2*unitScale a) < r) :
    ‖iteratedDeriv k (J (index a)) c‖ ≤ (k.factorial:ℝ) * (profile r) / s^k := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hs
    (DifferentiableOn.diffContOnCl (fun z _ ↦
      (analytic (index a) z).differentiableAt.differentiableWithinAt))
  intro z u
  obtain ⟨_,h,t⟩ := in_radius l m (sphere_subset_closedBall u)
  exact h.height_local t.le l

public theorem width_speed (a : ↑centers) :
    (∑ i ∈ Finset.range (index a + 1), ‖deriv (width (index a) i) a.val‖^2) ≤
      (9 * unitScale a)^2 := by
  have d := scale_pos a
  have b : (dist a.val a.val + 5/(32*unitScale a))*((1+(1:ℝ)/4)^2*unitScale a) < 1/4 := by
    rw [dist_self,zero_add]
    field_simp
    linarith
  have t := width_variation 1 (by positivity) (by norm_num) b
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at t
  exact t.trans (pow_le_pow_left₀ (by positivity) (by field_simp; linarith) _)

public theorem third_local (l : dist c a.val * unitScale a ≤ 1/32) :
    ‖deriv (deriv (deriv (J (index a)))) c‖ ≤ 704 * (unitScale a)^3 := by
  have d := scale_pos a
  have b : (dist c a.val + 1/(6*unitScale a))*((1+3/8)^2*unitScale a) < 3/8 := by
    field_simp
    linarith
  have t := return_variation 3 (by positivity) (by norm_num) b
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one] at t
  refine t.trans ?_
  norm_num [Nat.factorial,profile]
  field_simp
  norm_num

end
end MandelbrotArea.Periods.ReturnJet
