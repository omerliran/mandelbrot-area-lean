module

public import MandelbrotArea.RimReturnGapChronologyGains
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
# A common power controls the ratio of two radius losses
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

public lemma away_zero (q : 0 ≤ d) (t : d ≤ 1) (l : 0 ≤ B)
    (a : 1/16 ≤ A) (v : A ≤ 2*B) (k : 1-B ≤ 4*(1-A)^2)
    (w : d ≤ 1 - (1-A)^2/128) (x : 16384 ≤ n) :
    d^n ≤ B := by
  have h : 1 ≤ B * (1 + (n:ℝ)*(1-d)) := by
    have D : 16384 ≤ (n:ℝ) := by exact_mod_cast x
    have E : 1/32 ≤ B := by linarith only [a,v]
    have C := mul_le_mul_of_nonneg_right D (mul_nonneg l (sub_nonneg.mpr t))
    linarith only [C,k,w,mul_le_mul_of_nonneg_right E (sub_nonneg.mpr t)]
  have e := one_add_mul_le_pow (show -2 ≤ 1-d by linarith only [t]) n
  have m : 0 ≤ d*(1+(1-d)) := mul_nonneg q (by linarith only [t])
  have b : d*(1+(1-d)) ≤ 1 := by linarith only [sq_nonneg (1-d)]
  have y := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left e l))
    (pow_nonneg q n)
  rw [mul_one,mul_left_comm,← mul_pow] at y
  exact y.trans (mul_le_of_le_one_right l (pow_le_one₀ m b))

public lemma near_zero (t : 0 ≤ d) (u : d ≤ 1) (m : d^2 ≤ 8*A)
    (a : A ≤ 1/16) (v : A ≤ 2*B) (l : 16384 ≤ n) :
    d^n ≤ B := by
  apply (pow_le_pow_of_le_one t u (by omega : 10 ≤ n)).trans
  have b := (show d^2 ≤ 1/2 by linarith only [m,a])
  have e := pow_le_pow_left₀ (sq_nonneg _) b 4
  rw [show 10 = 2*4+2 from rfl,pow_add,pow_mul]
  have p := mul_le_mul_of_nonneg_right e (sq_nonneg d)
  linarith only [m,p,v]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
