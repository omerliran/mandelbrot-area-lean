module

public import MandelbrotArea.RimReturnGapDebitRadius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# Logarithmic cost of separating two precritical points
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma log_two (a : AnalyticOnNhd ℂ f (ball (0:ℂ) (1/2)))
    (y : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ 0)
    (x : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ z)
    (p : 0 < ‖z‖) :
    ‖deriv f 0‖ ≤ 2112 * ‖f 0‖ * (|Real.log (‖f 0‖/‖z‖)|+12) := by
  have j : z ≠ 0 := norm_pos_iff.mp p
  have U (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w / z ≠ 0 := div_ne_zero (y _ e) j
  have V (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w / z ≠ 1 :=
    fun t ↦ x _ e ((div_eq_one_iff_eq j).mp t)
  have H := schottky (f:=fun w ↦ f w / z) (fun _ e ↦ (a _ e).div_const) (by norm_num) U V
  rw [deriv_div_const,norm_div,norm_div,← mul_div_assoc,← mul_div_assoc,
    div_mul_eq_mul_div _ ‖z‖,div_le_div_iff_of_pos_right p] at H
  linarith only [H]

public lemma log_pair (a : AnalyticOnNhd ℂ f (ball (0:ℂ) (1/2))) (d : f 0 = c)
    (X : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ x)
    (Y : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ y)
    (p : 0 < dist x y) :
    ‖deriv f 0‖ ≤ 2112 * dist x c * (|Real.log (dist x c / dist x y)|+12) := by
  have U (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w - x ≠ 0 := sub_ne_zero.mpr (X _ e)
  have V (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w - x ≠ y-x :=
    fun t ↦ Y _ e (sub_left_injective t)
  rw [dist_comm,dist_eq_norm] at p
  have H := log_two (f:=fun w ↦ f w - x) (fun _ e ↦ (a _ e).sub analyticAt_const) U V p
  rw [deriv_sub_const,d,← dist_eq_norm,← dist_eq_norm,dist_comm c,dist_comm y] at H
  exact H

public lemma log_window (o : 0 < d) (t : 0 < r)
    (x : Real.exp (-L)*r ≤ d) (y : d ≤ Real.exp L*r) :
    |Real.log (r/d)| ≤ L := by
  rw [Real.log_div t.ne' o.ne',abs_le]
  have U := Real.log_le_log (mul_pos (Real.exp_pos _) t) x
  have V := Real.log_le_log o y
  rw [Real.log_mul (Real.exp_pos _).ne' t.ne', Real.log_exp] at U V
  constructor <;> linarith only [U,V]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
