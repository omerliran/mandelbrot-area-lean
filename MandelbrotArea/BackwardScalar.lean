module

public import MandelbrotArea.BackwardCoverage
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
A single quadratic inequality produces all the backward error
radii. The key estimate is the derivative at the smaller fixed
point of a real scalar quadratic.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}
variable {y b : ℝ}

public structure Linear (c : ℂ) (n : ℕ) (x v : ℕ → ℂ) : Prop where
  visit : ∀ i < n, x (i+1) = x i ^ 2 + c
  jet : ∀ i < n, v (i+1) = 2 * x i * v i + 1
  end_x : x n = 0
  end_v : v n = 0
  ne : ∀ i < n, x i ≠ 0

@[expose] public def weight (x : ℕ → ℂ) (i : ℕ) : ℝ :=
  ‖gain (fun j ↦ 2*x j) i‖

@[expose] public def envelope (x v : ℕ → ℂ) (r b : ℝ) (i : ℕ) : ℝ :=
  r * ‖v i‖ + b * weight x i

@[expose] public def total (x v : ℕ → ℂ) (r b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, envelope x v r b i ^ 2 / weight x (i+1)

public lemma weight_zero (x : ℕ → ℂ) : weight x 0 = 1 := norm_one

public lemma weight_step (x : ℕ → ℂ) (i : ℕ) :
    weight x (i+1) = 2*‖x i‖*weight x i := by
  rw [weight,gain,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp,weight]

public lemma weight_nonneg (x : ℕ → ℂ) (i : ℕ) : 0 ≤ weight x i := norm_nonneg _

public lemma total_nonneg (x v : ℕ → ℂ) (r b : ℝ) (n : ℕ) :
    0 ≤ total x v r b n :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (weight_nonneg _ _)

public lemma total_mono (x v : ℕ → ℂ) (r b : ℝ) : Monotone (total x v r b) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [total,total,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (weight_nonneg _ _))

public lemma scalar_fix (e : total x v r y n < y) :
    ∃ b ∈ Ico 0 y, total x v r b n = b := by
  have p := (total_nonneg _ _ _ _ _).trans_lt e
  let f := fun b ↦ total x v r b n - b
  have k : Continuous f := by unfold f total envelope; fun_prop
  obtain ⟨b,u,w⟩ := intermediate_value_Icc' p.le k.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f 0) by
      unfold f
      exact ⟨sub_nonpos.mpr e.le,by rw [sub_zero]; exact total_nonneg _ _ _ _ _⟩)
  have a : total x v r b n = b := sub_eq_zero.mp w
  exact ⟨b,⟨u.1,lt_of_le_of_ne u.2 (fun l ↦ by subst b; exact e.ne a)⟩,a⟩

namespace Linear
variable (h : Linear c n x v)
include h

public lemma pos_weight (l : i ≤ n) : 0 < weight x i := norm_pos_iff.mpr
  (gain_ne fun _ hj ↦ mul_ne_zero two_ne_zero (h.ne _ (hj.trans_le l)))

public lemma tangent (l : i < n) :
    (y-b) * (envelope x v r b i / ‖x i‖) ≤
      envelope x v r y i^2 / weight x (i+1) - envelope x v r b i^2 / weight x (i+1) := by
  rw [← sub_div,le_div_iff₀ (h.pos_weight l),weight_step]
  have q := norm_pos_iff.mpr (h.ne i l)
  rw [mul_assoc (y-b),show envelope x v r b i / ‖x i‖ * (2*‖x i‖ * weight x i) =
      2*envelope x v r b i*weight x i by field_simp]
  unfold envelope
  linarith [sq_nonneg ((y-b) * weight x i)]

public theorem small_sum (e : total x v r y n < y)
    (w : b < y) (d : total x v r b n = b) :
    ∑ i ∈ Finset.range n, envelope x v r b i / ‖x i‖ < 1 := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr w.le)
  rw [Finset.mul_sum,mul_one]
  refine (Finset.sum_le_sum (fun i hi ↦ h.tangent (r := r) (b := b) (y := y)
    (Finset.mem_range.mp hi))).trans_lt ?_
  rw [Finset.sum_sub_distrib,← total,← total,d]
  exact sub_lt_sub_right e _

end Linear

end Backward

end
end MandelbrotArea.Rigidity
