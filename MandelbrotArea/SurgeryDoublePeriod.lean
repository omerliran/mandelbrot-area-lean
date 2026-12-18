module

public import MandelbrotArea.SurgeryDoubleVariation
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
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
# A periodic displacement forces the derivative close to an integer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


@[expose] public def turn : ℂ := 2*π*Complex.I

public lemma turn_norm : ‖turn‖ = 2*π := by
  rw [turn,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

public lemma near_integer (a : AnalyticOnNhd ℂ f (ball 0 R)) (p : 16 < R) (t : 0 < A)
    (b : ∀ z ∈ ball (0:ℂ) R, ‖f z - f 0‖ ≤ A)
    (j : Complex.exp (f turn) = Complex.exp (f 0)) :
    ∃ n : ℤ, ‖(n:ℂ)-deriv f 0‖ ≤ 128*A/R^2 := by
  obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp j
  have k : ‖turn‖ < 8 := by rw [turn_norm]; linarith only [Real.pi_lt_four]
  have y := remainder a p t b k
  rw [h,add_sub_cancel_left,show 2*(π:ℂ)*Complex.I = turn from rfl,
    ← sub_mul,norm_mul] at y
  exact ⟨n,le_of_mul_le_mul_right y (by rw [turn_norm]; positivity)⟩

public lemma far_integer (l : α ≤ 1/2) (o : 1-α ≤ ‖v‖) (u : ‖v‖ ≤ 1-α/2) (n : ℤ) :
    α/2 ≤ ‖(n:ℂ)-v‖ := by
  by_cases e : n = 0
  · rw [e,Int.cast_zero,zero_sub,norm_neg]
    linarith only [o,l]
  have h : 1 ≤ ‖(n:ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs e
  linarith only [norm_sub_norm_le (n:ℂ) v,h,u]

public structure Step (A T α : ℝ) : Prop where
  old : A = 256*T
  large : 10^15 ≤ T
  size : 10^30*A ≤ T^2*α
  low : 0 < α
  high : α ≤ 1/2

public lemma Step.one (h : Step A T α) : 1 ≤ A := by
  linarith only [h.old,h.large]

public lemma Step.pos (h : Step A T α) : 0 < T := by
  linarith only [h.large]

public lemma Step.error (h : Step A T α) :
    128*A/(safe (T/4))^2 < α/2 := by
  rw [div_lt_iff₀ (pow_pos (safe_pos (by linarith only [h.large])) _),safe]
  linarith only [h.one,h.size]

end Double

end
end MandelbrotArea.Periods.Surgery
