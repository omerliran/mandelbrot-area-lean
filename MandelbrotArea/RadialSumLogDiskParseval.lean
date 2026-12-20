module

public import MandelbrotArea.RadialSumLogDiskRoots
public import MandelbrotArea.RadialSumRotationParseval
public import MandelbrotArea.RadialSumExteriorResolvent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The multiplier dependence of the logarithmic moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

open TracePair.Rotation

@[expose] public def normMean (f : ℂ → ℂ) (s : ℝ) : ℝ :=
  circleAverage (fun z ↦ ‖f (√s*z)‖^2) 0 1

public lemma inside (_s₀ : 0 ≤ s) (s₁ : s ≤ 1) (u : ‖z‖ ≤ 1) :
    ‖(√s:ℂ)*z‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) u).trans
    (Real.sqrt_le_one.mpr s₁)

public lemma mean_integrable (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    ContinuousOn (fun z : ℂ ↦ f (√s*z)) (closedBall 0 1) :=
  h.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ v ↦ mem_closedBall_zero_iff.mpr (inside s₀ s₁ (mem_closedBall_zero_iff.mp v)))

public lemma mean_square (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    HasSum (fun k ↦ ‖coeff f k‖^2*s^k) (normMean f s) := by
  let g := fun z : ℂ ↦ f (√s*z)
  let A := fun k ↦ coeff f k*(√s:ℂ)^k
  have H (z : ℂ) (e : ‖z‖ = 1) : HasSum (fun k ↦ A k*z^k) (g z) := by
    refine (analytic_series h (inside s₀ s₁ e.le)).congr_fun fun k ↦ ?_
    unfold A
    rw [mul_pow,mul_assoc]
  have d : ContinuousOn g (Metric.sphere (0:ℂ) 1) := (mean_integrable h s₀ s₁).mono sphere_subset_closedBall
  have q := Complex.reCLM.hasSum (cross H H)
  rw [← Complex.reCLM.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable (f:=fun z ↦ g z * conj (g z)) zero_le_one (d.mul d.star))] at q
  simp only [comp_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.reCLM_apply,Complex.ofReal_re] at q
  refine q.congr_fun fun i ↦ ?_
  unfold A
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,← pow_mul,mul_comm i, pow_mul,Real.sq_sqrt s₀]

public lemma analytic (U : ↑components) :
    AnalyticOnNhd ℂ (extended U) (closedBall 0 1) :=
  (Collar.spec U).analytic.mono (closedBall_subset_closedBall
    (le_add_of_nonneg_right (Collar.spec U).pos.le))

public lemma coefficient_eq (U : ↑components) (k : ℕ) :
    coeff (extended U) k = coefficient (central U) k := by
  have d : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  rw [coeff,coefficient,d.iteratedDeriv_eq k]

public theorem chart_series (U : ↑components) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    HasSum (fun k ↦ ‖coefficient (central U) (k+1)‖^2*s^(k+1))
      (normMean (extended U) s-‖extended U 0‖^2) := by
  have q := (hasSum_nat_add_iff' 1).mpr (mean_square (analytic U) s₀ s₁)
  rw [Finset.sum_range_one,pow_zero,mul_one,show coeff (extended U) 0 = extended U 0 by
    simp [coeff]] at q
  exact q.congr_fun fun i ↦ by rw [coefficient_eq]

end
end MandelbrotArea.Periods.RadialSum.LogDisk
