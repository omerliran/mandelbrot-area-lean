module

public import MandelbrotArea.RadialSumLogDiskLevels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One period at a time with summable domination
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
public theorem secant_period (p : ℕ) (a : 0 ≤ s) (b : s < 1) :
    HasSum (fun k ↦ secant s (p,k)) (slope (change (moving p)) 1 s) := by
  have h := ((response p a b.le).sub (response p zero_le_one le_rfl)).div_const (s-1)
  rw [slope_def_field]
  refine h.congr_fun fun k ↦ ?_
  rw [one_pow,mul_one,eq_div_iff (sub_ne_zero.mpr b.ne),secant,mul_right_comm,geom_sum_mul]
  ring

public theorem bound_period (p : ℕ) (a : 0 ≤ s) (b : s < 1) :
    ‖slope (change (moving p)) 1 s‖ ≤ area p/π :=
  (secant_period p a b).norm_le_of_bounded (first_moment p) fun k ↦ secant_norm a b.le (p,k)

public theorem limit_period (p : ℕ) :
    Tendsto (slope (change (moving p)) 1) (𝓝[<] 1) (𝓝 (area p/π)) := by
  have j (k : ℕ) : Tendsto (fun t ↦ secant t (p,k)) (𝓝[<] 1) (𝓝 ((k+1:ℝ)*row p k)) := by
    have u : Continuous fun t ↦ secant t (p,k) := by
      unfold secant
      fun_prop
    have v : secant 1 (p,k) = (k+1:ℝ)*row p k := by simp [secant]
    rw [← v]
    exact u.continuousWithinAt
  have a : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 := Ioo_mem_nhdsLT zero_lt_one
  rw [← (first_moment p).tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence (f:=fun t k ↦ secant t (p,k))
    (first_moment p).summable j (a.mono fun _ e k ↦ secant_norm e.1.le e.2.le (p,k))).congr' ?_
  exact a.mono fun _ e ↦ (secant_period p e.1.le e.2).tsum_eq

public theorem summed_periods :
    HasSum (fun p ↦ area p/π) (volume.real attracting/π) :=
  TracePair.contribution_total.prod_fiberwise TracePair.per_period

end
end MandelbrotArea.Periods.RadialSum.LogDisk
