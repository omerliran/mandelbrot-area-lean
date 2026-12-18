module

public import MandelbrotArea.Perturb
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Certifying a component by one orbit

The comparison uses the midpoint of a disk, which need not be a center.
Only proper divisors of n+1 need testing for earlier returns. The last
bound applies to any parameter c, including parameters outside the disk.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

public structure Test (a : ℂ) (r : ℝ) (n : ℕ) : Prop where
  pos : 0 < r
  inside : ‖critical n a‖ + err a r n < ‖deriv (critical n) a‖*r
  earlier : ∀ i < n, i+1 ∣ n+1 → change a r i < ‖critical i a‖

variable {a c w : ℂ} {r : ℝ} {n : ℕ}

public lemma exact_period (z : critical n w = 0)
    (p : ∀ i < n, i+1 ∣ n+1 → critical i w ≠ 0) :
    ∀ i < n, critical i w ≠ 0 := by
  have h : IsPeriodicPt (quad w) (n+1) 0 := (zero_start w n).trans z
  have u := h.minimalPeriod_pos (Nat.succ_pos _)
  have d := h.minimalPeriod_dvd
  have k := isPeriodicPt_minimalPeriod (quad w) 0
  intro i hi e
  have v : IsPeriodicPt (quad w) (i+1) 0 := (zero_start w i).trans e
  have l := Nat.le_of_dvd (Nat.succ_pos _) v.minimalPeriod_dvd
  apply p (minimalPeriod (quad w) 0-1) (by omega)
  · rwa [Nat.sub_add_cancel u]
  rw [← zero_start,Nat.sub_add_cancel u]
  exact k

public lemma component (z : critical n w = 0)
    (p : ∀ i < n, critical i w ≠ 0) :
    ∃ U : ↑components, period U = n+1 ∧ (central U).val = w ∧
      jac U = ‖centerDerivative w n‖ := by
  let a : ↑centers := ⟨w,n,z⟩
  let U := componentOf a
  have v := index_spec a
  have e : index a = n := le_antisymm
    (le_of_not_gt fun t ↦ v.2 _ t z) (le_of_not_gt fun t ↦ p _ t v.1)
  change period U - 1 = n at e
  have d : period U = n+1 := by have := period_pos U; omega
  have j : central U = a := center_bijection.injective (central_spec U)
  exact ⟨U,d,by rw [j],by rw [jac,j,e]⟩

@[expose] public def cost (c a : ℂ) (r : ℝ) (n : ℕ) : ℝ :=
  ((dist c a + r)*steep a r n)^2

namespace Test
variable (t : Test a r n)
include t

public theorem root : ∃ w ∈ closedBall a r, critical n w = 0 := by
  apply zero_of_comparison (G := fun z ↦ deriv (critical n) a*(z-a))
    t.pos (critical_entire n) (by fun_prop) (mem_closedBall_self t.pos.le) (by simp)
  intro w hw
  rw [mem_sphere] at hw
  have h := error_bound hw.le n
  have k := norm_sub_norm_le (critical n w - deriv (critical n) a * (w-a)) (critical n a)
  rw [sub_right_comm] at k
  rw [norm_mul (deriv (critical n) a),← dist_eq_norm w a,hw]
  linarith [t.inside]

public lemma first (hw : dist w a ≤ r) (z : critical n w = 0) :
    ∀ i < n, critical i w ≠ 0 := by
  apply exact_period z
  intro i p d e
  have l := movement hw i
  rw [e,zero_sub,norm_neg] at l
  exact (t.earlier i p d).not_ge l

public theorem find (c : ℂ) : ∃ U : ↑components, period U = n+1 ∧
    dist a (central U).val ≤ r ∧ score c U ≤ cost c a r n := by
  obtain ⟨w,hw,hz⟩ := t.root
  have d := mem_closedBall.mp hw
  obtain ⟨U,hu,j,k⟩ := component hz (t.first d hz)
  refine ⟨U,hu,?_,?_⟩
  · rwa [j,dist_comm]
  rw [score,cost,j,k]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (dist_triangle_right c w a |>.trans (add_le_add le_rfl d))
      (steep_bound d n) (norm_nonneg _) (add_nonneg dist_nonneg t.pos.le)) _

end Test

public theorem covered {c : ℂ} {b : ℕ → ℕ} (inc : StrictMono b)
    {a : ℕ → ℂ} {r : ℕ → ℝ} (t : ∀ j, Test (a j) (r j) (b j))
    {K : ℝ} (k : 0 < K)
    (h : ∀ j, cost c (a j) (r j) (b j) ≤ K*((j:ℝ)+1)) : Ample c := by
  choose U m using fun j ↦ (t j).find c
  refine ample_of_scores U ?_ k fun j ↦ (m j).2.2.trans (h j)
  intro i j e
  exact inc.injective (Nat.succ.inj ((m i).1.symm.trans ((congrArg period e).trans (m j).1)))

end
end MandelbrotArea.Periods.Return
