module

public import MandelbrotArea.TraceMeans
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Stability of the lower mean square under perturbations of vanishing mean square
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable {s t θ : ℝ} {u v : ℕ → ℂ}

lemma split_bound (z w : ℂ) (o : 0 < s) (p : s < 1) :
    s * ‖z‖^2 ≤ ‖z-w‖^2 + (s/(1-s))*‖w‖^2 := by
  have a := pow_le_pow_left₀ (norm_nonneg z) (norm_le_norm_sub_add z w) 2
  have b : 0 < 1-s := sub_pos.mpr p
  refine (mul_le_mul_of_nonneg_left a o.le).trans ?_
  field_simp
  nlinarith only [sq_nonneg ((1-s)*‖z-w‖-s*‖w‖)]

public lemma split_total (n : ℕ) (o : 0 < s) (p : s < 1) (u v : ℕ → ℂ) :
    s * (∑ j ∈ Finset.range n, ‖u j‖^2) ≤ (∑ j ∈ Finset.range n, ‖u j-v j‖^2) +
      s/(1-s) * (∑ j ∈ Finset.range n, ‖v j‖^2) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ split_bound _ _ o p

@[expose] public def Small (v : ℕ → ℂ) :=
  Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖v j‖^2) atTop (𝓝 0)

public lemma small_of_tendsto (t : Tendsto v atTop (𝓝 0)) : Small v := by
  simpa only [Small,norm_zero,zero_pow (show 2 ≠ 0 by decide)] using (t.norm.pow 2).cesaro

public theorem keep_mass (p : 0 < θ) (d : θ < 1)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, ‖u j‖^2) (a : Small v) :
    ∃ᶠ n : ℕ in atTop, θ*n < ∑ j ∈ Finset.range n, ‖u j-v j‖^2 := by
  obtain ⟨s,x,y⟩ := exists_between d
  have r := p.trans x
  obtain ⟨t,l,w⟩ := exists_between ((div_lt_one r).mpr x)
  have o := (div_pos p r).trans l
  have e : 0 < s*t-θ := sub_pos.mpr ((div_lt_iff₀' r).mp l)
  have b := (Tendsto.const_mul (s/(1-s)) a)
  rw [mul_zero] at b
  apply ((h t o w).and_eventually ((b.eventually (gt_mem_nhds e)).and
    (eventually_gt_atTop 0))).mono
  intro n m
  obtain ⟨H,Q,k⟩ := m
  have g : 0 < (n:ℝ) := by exact_mod_cast k
  simp only [← div_eq_inv_mul,← mul_div_assoc] at Q
  linarith only [mul_lt_mul_of_pos_left H r,(div_lt_iff₀ g).mp Q,split_total n r y u v]

public theorem perturbed (h : Renorm.InfiniteReturns c) (p : 0 < θ) (d : θ < 1) (a : Small v) :
    ∃ᶠ n : ℕ in atTop, θ*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c - v j‖^2 :=
  keep_mass (u:=fun j ↦ trace (j+1) c) p d (fun _ ↦ trace_means h) a

end
end MandelbrotArea.Periods.Susceptibility
