module

public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.TraceLogarithm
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The maximum modulus tends to infinity

Finite Parseval sums suffice. Each large finite segment of the
coefficient energy forces a large value on every sufficiently large
concentric circle.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u : ℂ} {r R B : ℝ}

@[expose] public def radialEnergy (c : ℂ) (n : ℕ) (r : ℝ) :=
  ∑ i ∈ Finset.range n, ‖weightedTerm c r i‖^2

public lemma circle_energy (s : InfiniteReturns c) (a : 0 ≤ r) (b : r < 1)
    (v : ∀ w : ℂ, ‖w‖ = 1 → ‖determinant c (r*w)‖ ≤ B) (n : ℕ) :
    radialEnergy c n r ≤ (B+1)^2 := by
  have p : ‖(r:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_of_nonneg a]
  obtain ⟨m,l,u,h⟩ := ((eventually_ge_atTop n).and ((eventually_gt_atTop 0).and
    ((tendsto_sum_nat_add (fun j ↦ ‖weightedTerm c r j‖)).eventually_lt_const one_pos))).exists
  have d : radialEnergy c n r ≤ radialEnergy c m r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) (fun _ _ _ ↦ sq_nonneg _)
  refine d.trans (polynomial_energy u _ ?_)
  intro w e
  have q : ‖(r:ℂ)*w‖ < 1 := by rwa [norm_mul,e,mul_one]
  have t := determinant_terms s q
  have y (i) : weightedTerm c (r*w) i = weightedTerm c r i * w^i := by
    unfold weightedTerm
    rw [mul_pow]
    ring
  have k := norm_tsum_le_tsum_norm (f:=fun i ↦ weightedTerm c (r*w) (i+m))
    ((summable_nat_add_iff m).mpr t).norm
  have j (i) : ‖weightedTerm c (r*w) i‖ = ‖weightedTerm c r i‖ := by
    rw [y,norm_mul,norm_pow,e,one_pow,mul_one]
  simp_rw [j] at k
  have f := v w e
  rw [determinant,← t.sum_add_tsum_nat_add m] at f
  simp_rw [← y]
  have g := norm_sub_le (∑' i, weightedTerm c (r*w) i) (∑' i, weightedTerm c (r*w) (i+m))
  rw [← t.sum_add_tsum_nat_add m,add_sub_cancel_right] at g
  exact g.trans (add_le_add f (k.trans h.le))

public lemma radial_large (s : InfiniteReturns c) (B : ℝ) :
    ∃ n, B < radialEnergy c n 1 := by
  by_contra! t
  have d : Summable (fun i ↦ ‖(dyn c i)⁻¹‖^2) := by
    apply summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c:=B)
    intro n
    simpa [radialEnergy,weightedTerm] using t n
  obtain ⟨ε,u,v⟩ := recurrent s
  obtain ⟨n,p,h⟩ := (v.and_eventually (d.tendsto_atTop_zero.eventually_lt_const u)).exists
  exact h.not_ge p

public theorem large_circle (s : InfiniteReturns c) (B : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ w : ℂ, ‖w‖ = 1 ∧ B < ‖determinant c (r*w)‖ := by
  obtain ⟨n,v⟩ := radial_large s ((B+1)^2)
  have j : Continuous (radialEnergy c n) := by
    unfold radialEnergy weightedTerm
    exact continuous_finsetSum _ fun i _ ↦ by fun_prop
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    (j.continuousAt.eventually (lt_mem_nhds v)).filter_mono nhdsWithin_le_nhds] with r p h
  by_contra! b
  exact (not_le.mpr h) (circle_energy s p.1.le p.2 b n)

end
end MandelbrotArea.Periods.Susceptibility
