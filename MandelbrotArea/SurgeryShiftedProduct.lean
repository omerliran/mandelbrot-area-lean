module

public import MandelbrotArea.SurgeryChebyshevProduct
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
# Replacing powers of the center by products of exterior factors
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

/-- Move each node onto the complement of the analytic domain,
keeping the radial distance from the zero. -/
@[expose] public def shift (Z : List ℝ) (Q : ℝ → ℂ) (z : ℂ) :=
  (Z.map fun b ↦ z-Q b).prod

public lemma analytic (Z : List ℝ) (Q : ℝ → ℂ) (x : ℂ) :
    AnalyticAt ℂ (shift Z Q) x := by
  induction Z with
  | nil => exact analyticAt_const
  | cons b Z ih => exact (analyticAt_id.sub analyticAt_const).mul ih

public lemma shift_ne (v : ∀ b ∈ Z, z ≠ Q b) : shift Z Q z ≠ 0 := by
  induction Z with
  | nil => simp [shift]
  | cons b Z ih =>
    exact mul_ne_zero (sub_ne_zero.mpr (v b List.mem_cons_self))
      (ih (fun _ i ↦ v _ (List.mem_cons_of_mem _ i)))

public lemma shift_norm (Z : List ℝ) (Q : ℝ → ℂ) (z : ℂ) (v : 0 < d) :
    ‖shift Z Q z‖ = d^Z.length * (Z.map fun b ↦ dist z (Q b)/d).prod := by
  induction Z with
  | nil => simp [shift]
  | cons b Z ih =>
    rw [show shift (b::Z) Q z = (z-Q b)*shift Z Q z by rfl,norm_mul,← dist_eq_norm,ih,
      List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    field_simp

public lemma Nodes.shift_upper (h : Nodes Z n 0) (p : 0 < r)
    (v : ∀ b, 1 < b → dist (Q b) a = r*b) (l : 0 < dist c a) :
    ‖shift Z Q c‖ ≤ (dist c a * price (r/dist c a)) ^ (2^n) := by
  rw [shift_norm Z Q c l,h.count,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply h.minorizes _ (by positivity)
  intro b t
  refine ⟨div_nonneg dist_nonneg l.le,?_⟩
  have y := dist_triangle_right c (Q b) a
  rw [v b (h.large b t)] at y
  rw [div_le_iff₀ l]
  field_simp
  linarith only [y]

public lemma Nodes.shift_lower (h : Nodes Z n 0)
    (v : ∀ b, 1 < b → dist (Q b) a = r*b) (l : 0 < dist z a)
    (k : 0 < ε) (u : ε ≤ 1) (w : ∀ b, 1 < b → ε*dist z a ≤ dist z (Q b)) :
    ε*dist z a^(2^n) ≤ (2*((2:ℝ)^n))*‖shift Z Q z‖ := by
  rw [shift_norm Z Q z l,h.count,mul_left_comm,mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply h.dominates (u:=r/dist z a) _ k.le u
  intro b t
  have g := h.large b t
  refine ⟨?_,(le_div_iff₀ l).mpr (w b g)⟩
  have y := dist_triangle z (Q b) a
  have j := dist_triangle (Q b) z a
  rw [dist_comm (Q b) z,v b g] at j
  rw [v b g] at y
  rw [abs_le]
  constructor
  · field_simp
    linarith only [j]
  field_simp
  linarith only [y]

end Barrier

end
end MandelbrotArea.Periods.Surgery
