module

public import MandelbrotArea.SurgeryChebyshevNodes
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
# A quantitative lower bound for a displaced polynomial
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

/-- The normalized product bounds either value or first derivative. -/
public theorem row_estimate (Z : List ℝ) (v : ℝ → ℝ)
    (p : 0 ≤ ε) (h : ∀ b ∈ Z, 1 < b ∧ |1-b*u| ≤ v b ∧ ε ≤ v b) :
    ∃ d, HasDerivAt (row Z) d u ∧
      |row Z u| ≤ (Z.map v).prod ∧ ε*|d| ≤ Z.sum*(Z.map v).prod := by
  induction Z with
  | nil =>
    refine ⟨0,?_,by simp [row],by simp⟩
    simpa only [show row [] = fun _ ↦ (1:ℝ) by funext z;simp [row]] using
      hasDerivAt_const u (1:ℝ)
  | cons b Z ih =>
    obtain ⟨q,k,l⟩ := h b List.mem_cons_self
    obtain ⟨d,j,a,w⟩ := ih (fun t i ↦ h t (List.mem_cons_of_mem _ i))
    have g := ((hasDerivAt_id' u).const_mul b).const_sub 1
    have y : row (b::Z) = fun t ↦ (1-b*t)*row Z t := by funext t;simp [row]
    rw [y,List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨_,g.mul j,?_,?_⟩
    · rw [abs_mul]
      exact mul_le_mul k a (abs_nonneg _) (p.trans l)
    simp only [mul_one]
    have A := mul_le_mul_of_nonneg_left
      (abs_add_le (-b * row Z u) ((1-b*u)*d)) p
    rw [abs_mul,abs_neg,abs_of_pos (one_pos.trans q),abs_mul] at A
    have T := mul_le_mul k w (mul_nonneg p (abs_nonneg _)) (p.trans l)
    have H := mul_le_mul_of_nonneg_left (mul_le_mul l a (abs_nonneg _) (p.trans l))
      (one_pos.trans q).le
    linarith only [A,T,H]

public theorem Nodes.dominates (h : Nodes Z n 0) (v : ℝ → ℝ)
    (p : 0 ≤ ε) (l : ε ≤ 1)
    (w : ∀ b ∈ Z, |1-b*u| ≤ v b ∧ ε ≤ v b) :
    ε ≤ 2*((2:ℝ)^n)*(Z.map v).prod := by
  obtain ⟨d,j,a,f⟩ := row_estimate Z v p (fun b i ↦ ⟨h.large b i,w b i⟩)
  have y : wave n = row Z := by funext t;simpa only [sub_zero,one_mul] using h.product t
  have z := derived n u
  rw [y] at z
  have e := z.unique j
  have m : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [h.weight,sub_zero,div_one] at f
  have t := high n u
  rw [y,e] at t
  rcases t with g|g
  · have q := mul_le_mul m (g.trans a) (by norm_num : (0:ℝ) ≤ 1/2)
      (zero_le_one.trans m)
    linarith only [l,q]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  linarith only [f,mul_le_mul_of_nonneg_left g p]

public theorem Nodes.minorizes (h : Nodes Z n 0) (v : ℝ → ℝ)
    (p : 0 ≤ u) (w : ∀ b ∈ Z, 0 ≤ v b ∧ v b ≤ 1+b*u) :
    (Z.map v).prod ≤ price u ^ (2^n) := by
  have t : (Z.map v).prod ≤ row Z (-u) := by
    clear h
    induction Z with
    | nil => simp [row]
    | cons b Z ih =>
      obtain ⟨t,l⟩ := w b List.mem_cons_self
      have x := ih (fun _ i ↦ w _ (List.mem_cons_of_mem _ i))
      have y : 0 ≤ (Z.map v).prod := List.prod_nonneg
        (fun a e ↦ by obtain ⟨b,i,rfl⟩ := List.mem_map.mp e;exact (w b (List.mem_cons_of_mem _ i)).1)
      simp only [row,List.map_cons,List.prod_cons,mul_neg,sub_neg_eq_add] at x ⊢
      exact mul_le_mul l x y (t.trans l)
  have f := h.product (-u)
  rw [sub_zero,sub_zero,one_mul] at f
  exact t.trans (f.symm.trans_le (outside p n))

end Barrier

end
end MandelbrotArea.Periods.Surgery
