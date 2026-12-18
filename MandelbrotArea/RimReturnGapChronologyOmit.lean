module

public import MandelbrotArea.RimReturnGapChronologyForward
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
# A two-value estimate on an analytic disk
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma log_cost (p : 0 < r) (l : r ≤ K) :
    r*(|Real.log r|+12) ≤ K^2+1+12*K := by
  have e := pow_le_pow_left₀ p.le l 2
  rcases le_total 0 (Real.log r) with z|z
  · rw [abs_of_nonneg z]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) p.le,
      l,p,e]
  rw [abs_of_nonpos z,← Real.log_inv]
  have D := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr p)) p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne'] at D
  linarith only [D,l,p,sq_nonneg K]

@[expose] public def price (K : ℝ) := 2112*(K^2+1+12*K)

public lemma price_pos (p : 0 < K) : 0 < price K := by unfold price;positivity

public lemma two (a : AnalyticOnNhd ℂ f (ball (0:ℂ) (1/2)))
    (y : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ 0)
    (x : ∀ w ∈ ball (0:ℂ) (1/2), f w ≠ z)
    (p : 0 < ‖z‖) (l : ‖f 0‖ ≤ K*‖z‖) :
    ‖deriv f 0‖ ≤ price K * ‖z‖ := by
  have j : z ≠ 0 := norm_pos_iff.mp p
  have U (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w / z ≠ 0 := div_ne_zero (y _ e) j
  have V (w) (e : w ∈ ball (0:ℂ) (1/2)) : f w / z ≠ 1 :=
    fun t ↦ x _ e ((div_eq_one_iff_eq j).mp t)
  have H := schottky (f:=fun w ↦ f w / z) (fun _ e ↦ (a _ e).div_const) (by norm_num) U V
  have G := log_cost (norm_pos_iff.mpr (U 0 (mem_ball_self (by norm_num))))
    (show ‖f 0/z‖ ≤ K by rw [norm_div,div_le_iff₀ p];exact l)
  rw [deriv_div_const,norm_div] at H
  rw [← div_le_iff₀ p,price]
  linarith only [H,G]

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
