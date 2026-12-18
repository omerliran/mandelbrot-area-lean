module

public import MandelbrotArea.RimReturnGapRigidDivide
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Propagation of a sample bound through a divided difference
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma quotient_value (p : 0 < R) (e : 0 < d)
    (b : d*R ≤ dist z u) (l : ‖f z‖ ≤ δ) (r : ‖f u‖ ≤ δ) :
    ‖quotient f u R z‖ ≤ 2/d*δ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ e]
  apply le_of_mul_le_mul_right _ p
  have H := quotient_eq f p u z
  rw [dist_eq_norm (f z)] at H
  linarith only [H,mul_le_mul_of_nonneg_right b (norm_nonneg (quotient f u R z)),
    mul_le_mul_of_nonneg_left ((norm_sub_le (f z) (f u)).trans (add_le_add l r)) p.le]

public lemma quotient_back (p : 0 < R) (b : dist u x ≤ R/32) (t : dist z x ≤ R/32)
    (l : ‖quotient f u R z‖ ≤ A) (r : ‖f u‖ ≤ δ) :
    ‖f z‖ ≤ δ + A/16 := by
  have V : dist z u ≤ R/16 := by linarith only [b,t,dist_triangle_right z u x]
  have U : dist (f z) (f u) ≤ A/16 := by
    apply le_of_mul_le_mul_left _ p
    rw [← quotient_eq f p u z]
    exact (mul_le_mul V l (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [dist_eq_norm] at U
  linarith only [r,U,norm_le_norm_sub_add (f z) (f u)]

public lemma recurse (e : 0 < d) (a : 0 ≤ δ) (n : ℕ) (A : ℝ) :
    δ + ((1/4:ℝ)^n*(4*A)+(1+2/d)^n*(2/d*δ))/16 ≤
      (1/4:ℝ)^(n+1)*A+(1+2/d)^(n+1)*δ := by
  have H : 1 ≤ (1+2/d)^n := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [pow_succ,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right H a,show 0 ≤ (1+2/d)^n*(2/d*δ) by positivity]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
