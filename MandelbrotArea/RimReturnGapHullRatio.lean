module

public import MandelbrotArea.RimReturnGapHullCircle
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The radial projection of terminal preimages approximates a prescribed level
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma close (p : 0 < d) (a : 1 ≤ A) (b : 1 ≤ B) (u : 0 < η)
    (h : dist y c ≤ A*d) (w : d ≤ B*dist z c) (l : dist x z < η*d) (m : 2*B*η ≤ 1) :
    x ≠ c ∧ |((y-c)/(x-c)).re - ((y-c)/(z-c)).re| < 2*A*B^2*η := by
  have X := one_pos.trans_le a
  have Y := one_pos.trans_le b
  have k : d ≤ 2*B*dist x c := by
    linarith only [w,mul_le_mul_of_nonneg_right m p.le,mul_lt_mul_of_pos_left l Y,
      mul_le_mul_of_nonneg_left (dist_triangle_left z c x) Y.le,dist_comm x z,
      congrArg (B*·) (dist_comm x z),congrArg (B*·) (dist_comm c x)]
  have P := pos_of_mul_pos_right (p.trans_le k) (by positivity)
  have Q := pos_of_mul_pos_right (p.trans_le w) Y.le
  have x₀ := sub_ne_zero.mpr (dist_pos.mp P)
  have z₀ := sub_ne_zero.mpr (dist_pos.mp Q)
  refine ⟨dist_pos.mp P,?_⟩
  have M : ‖(y-c)/(x-c)‖ ≤ 2*A*B := by
    rw [norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ P]
    linarith only [h,mul_le_mul_of_nonneg_left k X.le]
  have J : ‖(z-x)/(z-c)‖ < B*η := by
    rw [norm_div,← dist_eq_norm,← dist_eq_norm,div_lt_iff₀ Q,dist_comm z]
    linarith only [l,mul_le_mul_of_nonneg_left w u.le]
  rw [← Complex.sub_re]
  apply lt_of_le_of_lt (Complex.abs_re_le_norm _) _
  rw [show (y-c)/(x-c)-(y-c)/(z-c) = (y-c)/(x-c)*((z-x)/(z-c)) by field_simp;ring,
    norm_mul]
  exact ((mul_le_mul_of_nonneg_right M (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left J (by positivity))).trans_eq (by ring)

public lemma circle_at (i : 0 < τ) (j : τ ≤ 1) (e : y ≠ c)
    (w : dist y c ≤ A*r^2) (a : A ≤ T*τ)
    (h : ∀ S : Set ℂ, Last c n r T η S → y ∉ solid S) :
    ∃ x z : ℂ, (quad c)^[n] z = 0 ∧ dist x z < η*r^2 ∧
      (x ≠ c → ((y-c)/(x-c)).re = τ) := by
  let v := (y-c)/((2*τ : ℝ):ℂ)
  have p : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr e)
    (Complex.ofReal_ne_zero.mpr (by positivity)))
  have W : y-c = ((2*τ:ℝ):ℂ) * v := (mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  have E : 2*‖v‖ ≤ T*r^2 := by
    rw [dist_eq_norm,W,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at w
    apply le_of_mul_le_mul_left _ i
    linarith only [w,mul_le_mul_of_nonneg_right a (sq_nonneg r)]
  have M : dist y (c+v) ≤ ‖v‖ := by
    rw [dist_eq_norm,← sub_sub,W,← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨by linarith only [i],by linarith only [j]⟩)
  have O : dist c (c+v) = ‖v‖ := by simp [dist_eq_norm]
  obtain ⟨x,m,z,l,g⟩ := ring_hit p E O M h
  refine ⟨x,z,l,g,fun x₀ ↦ ?_⟩
  rw [W,mul_div_assoc,Complex.re_ofReal_mul,
    projection v x₀ ((mem_sphere.mp m).trans O.symm)]
  ring

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
