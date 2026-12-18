module

public import MandelbrotArea.SurgeryShiftedProduct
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
# Multiplicative comparison by functions without zeros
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

/-- Replace a power of a possibly singular factor by an analytic
function with no zeros on the closure. -/
@[expose] public def Major (S : Set ℂ) (c : ℂ) (f : ℂ → ℂ) (M : ℝ) (n : ℕ) :=
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closure S) ∧
    (∀ z ∈ closure S, g z ≠ 0) ∧ ‖g c‖ ≤ M^(2^n) ∧
    ∀ z ∈ frontier S, ‖f z‖^(2^n) ≤ ‖g z‖

public structure Bound (S : Set ℂ) (c : ℂ) (f : ℂ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  approx : ∀ b : ℝ, 1 < b → ∀ᶠ n : ℕ in atTop, Major S c f (b*M) n

public lemma Major.mul (h : Major S c f M n) (k : Major S c φ B n) :
    Major S c (fun z ↦ f z*φ z) (M*B) n := by
  obtain ⟨g,a,p,t,q⟩ := h
  obtain ⟨G,y,l,u,w⟩ := k
  refine ⟨fun z ↦ g z*G z,fun _ m ↦ (a _ m).mul (y _ m),
    fun _ m ↦ mul_ne_zero (p _ m) (l _ m),?_,fun z m ↦ ?_⟩
  · rw [norm_mul,mul_pow]
    exact mul_le_mul t u (norm_nonneg _) ((norm_nonneg _).trans t)
  rw [norm_mul,norm_mul,mul_pow]
  exact mul_le_mul (q _ m) (w _ m) (by positivity) (norm_nonneg _)

public lemma Bound.mul (h : Bound S c f M) (k : Bound S c φ B) :
    Bound S c (fun z ↦ f z*φ z) (M*B) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,fun b t ↦ ?_⟩
  have l : 1 < Real.sqrt b := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans t.le),Real.sqrt_nonneg b,t]
  filter_upwards [h.approx _ l,k.approx _ l] with n u v
  simpa only [mul_mul_mul_comm (Real.sqrt b) M,← sq,Real.sq_sqrt (zero_le_one.trans t.le)] using
    u.mul v

public lemma original (a : AnalyticOnNhd ℂ f (closure S))
    (p : ∀ z ∈ closure S, f z ≠ 0) : Bound S c f ‖f c‖ := by
  refine ⟨norm_nonneg _,fun _ t ↦ Eventually.of_forall fun n ↦
    ⟨fun z ↦ f z^(2^n),fun _ m ↦ (a _ m).pow _,fun _ m ↦ pow_ne_zero _ (p _ m),?_,?_⟩⟩
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) t.le) _
  exact fun _ _ ↦ (norm_pow _ _).ge

end Barrier

end
end MandelbrotArea.Periods.Surgery
