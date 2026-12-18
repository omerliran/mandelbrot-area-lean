module

public import MandelbrotArea.RimReturnGapHullRatio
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
# All real projections of reciprocal preimages at nearby directions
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

public lemma across (i : 0 < τ) (j : τ ≤ u.re) : ‖((2*τ:ℝ):ℂ)-u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.re_ofReal_mul,
    Complex.conj_re,Complex.normSq_eq_norm_sq,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left j i.le]

public lemma line (i : 0 < τ) (j : τ ≤ u.re) (e : y ≠ c)
    (w : ‖u‖ * dist y c ≤ A*r^2) (a : A ≤ T*τ)
    (h : ∀ S : Set ℂ, Last c n r T η S → y ∉ solid S) :
    ∃ x z : ℂ, (quad c)^[n] z = 0 ∧ dist x z < η*r^2 ∧
      (x ≠ c → (u*(y-c)/(x-c)).re = τ) := by
  let v := u*(y-c)/((2*τ : ℝ):ℂ)
  have U : u ≠ 0 := by intro D;rw [D,Complex.zero_re] at j;exact i.not_ge j
  have p : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (mul_ne_zero U (sub_ne_zero.mpr e))
    (Complex.ofReal_ne_zero.mpr (by positivity)))
  have W : u*(y-c) = ((2*τ:ℝ):ℂ) * v := (mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  have E : 2*‖v‖ ≤ T*r^2 := by
    rw [dist_eq_norm,← norm_mul,W,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at w
    apply le_of_mul_le_mul_left _ i
    linarith only [w,mul_le_mul_of_nonneg_right a (sq_nonneg r)]
  have M : dist y (c+v) ≤ ‖v‖ := by
    rw [dist_eq_norm,← sub_sub]
    apply le_of_mul_le_mul_left _ (show 0 < ‖((2*τ:ℝ):ℂ)‖ from
      norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
    rw [← norm_mul,← norm_mul,mul_sub,← W,← sub_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (across i j) (norm_nonneg _)
  have O : dist c (c+v) = ‖v‖ := by simp [dist_eq_norm]
  obtain ⟨x,m,z,l,g⟩ := ring_hit p E O M h
  refine ⟨x,z,l,g,fun x₀ ↦ ?_⟩
  rw [W,mul_div_assoc,Complex.re_ofReal_mul,
    projection v x₀ ((mem_sphere.mp m).trans O.symm)]
  ring

public theorem dense (a : 1 ≤ A) (b : 1 ≤ B) (q : 0 < ε)
    (k : 2*B*η ≤ 1) (v : 0 < η) (g : 2*A*B^2*η ≤ ε)
    (e : y ≠ c) (w : dist y c ≤ A*r^2) (p : 0 < r)
    (h : ∀ S : Set ℂ, Last c n r (A/ε) η S → y ∉ solid S)
    (m : ∀ z, (quad c)^[n] z = 0 → r^2 ≤ B*dist z c)
    (d : ‖u‖ ≤ 1) (i : ε ≤ τ) (j : τ ≤ u.re) :
    ∃ z : ℂ, (quad c)^[n] z = 0 ∧ |(u*(y-c)/(z-c)).re - τ| < ε := by
  have X := one_pos.trans_le a
  have L : ‖u‖ * dist y c ≤ A*r^2 := (mul_le_of_le_one_left dist_nonneg d).trans w
  have M : A ≤ A/ε*τ :=
    (div_mul_cancel₀ A q.ne').ge.trans (mul_le_mul_of_nonneg_left i (by positivity))
  obtain ⟨x,z,l,H,N⟩ := line (q.trans_le i) j e L M h
  have W : dist (u*(y-c)+c) c ≤ A*r^2 := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,← dist_eq_norm];exact L
  obtain ⟨o,D⟩ := close (sq_pos_of_pos p) a b v W (m z l) H k
  rw [add_sub_cancel_right,N o,abs_sub_comm] at D
  exact ⟨z,l,D.trans_le g⟩

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
