module

public import MandelbrotArea.SurgeryBarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A lower bound at every point from the comparison on the boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

public lemma Bound.one (S : Set ℂ) (c : ℂ) : Bound S c (fun _ ↦ 1) 1 := by
  simpa only [norm_one] using (original (S:=S) (c:=c) (f:=fun _ ↦ 1)
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ one_ne_zero))

public lemma Bound.pow (h : Bound S c f M) (k : ℕ) :
    Bound S c (fun z ↦ f z^k) (M^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Bound.one S c
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

public lemma Bound.prod {ι : Type*} {F : ι → ℂ → ℂ} {K : ι → ℝ} {I : Finset ι}
    (p : ∀ i ∈ I, Bound S c (F i) (K i)) :
    Bound S c (fun z ↦ ∏ i ∈ I, F i z) (∏ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Bound.one S c
  | @insert i I y ih =>
    simp only [Finset.prod_insert y]
    exact (p _ (Finset.mem_insert_self _ _)).mul
      (ih fun _ l ↦ p _ (Finset.mem_insert_of_mem l))

public lemma Major.minimum (h : Major S c f M n) (a : Bornology.IsBounded S)
    (u : c ∈ closure S) (d : 0 < B) (p : 0 ≤ M)
    (v : ∀ z ∈ frontier S, B ≤ ‖f z‖) :
    B ≤ M := by
  obtain ⟨g,j,k,t,w⟩ := h
  have y : ∀ z ∈ frontier S, ‖g⁻¹ z‖ ≤ (B^(2^n))⁻¹ := by
    intro z m
    rw [Pi.inv_apply,norm_inv]
    exact (inv_le_inv₀ (norm_pos_iff.mpr (k _ m.1)) (by positivity)).mpr
      ((pow_le_pow_left₀ d.le (v _ m) _).trans (w _ m))
  have b := Complex.norm_le_of_forall_mem_frontier_norm_le a
    (j.inv k).differentiableOn.diffContOnCl y u
  rw [Pi.inv_apply,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (k _ u)) (by positivity)] at b
  exact le_of_pow_le_pow_left₀ (by positivity) p (b.trans t)

public theorem Bound.minimum (h : Bound S c f M) (a : Bornology.IsBounded S)
    (u : c ∈ closure S) (d : 0 < B) (v : ∀ z ∈ frontier S, B ≤ ‖f z‖) :
    B ≤ M := by
  have w : ∀ᶠ b : ℝ in 𝓝[>] 1, B ≤ b*M := by
    filter_upwards [self_mem_nhdsWithin] with t l
    obtain ⟨n,b⟩ := (h.approx t l).exists
    exact b.minimum a u d (mul_nonneg (zero_le_one.trans (le_of_lt l)) h.nonneg) v
  simpa only [one_mul] using ge_of_tendsto ((show Tendsto (fun b : ℝ ↦ b*M) (𝓝 1) (𝓝 (1*M)) from
      (continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds) w

end Barrier

end
end MandelbrotArea.Periods.Surgery
