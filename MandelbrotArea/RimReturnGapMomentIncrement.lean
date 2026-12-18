module

public import MandelbrotArea.RimReturnGapMomentShift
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
# Quadratic error in the reciprocal displacement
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma small_weight (p : 0 < ε) (k : 16*squares c i n ≤ ε^2)
    (l : i ≤ j) (u : j < n) : 4*‖weightAt c j‖ ≤ ε := by
  apply le_of_sq_le_sq _ p.le
  linarith only [k,component c l u]

public lemma incremental (v : ‖x‖*ε ≤ 1) (u : 4*‖z‖ ≤ ε) (a : x ≠ 0) :
    x*(1+z*x) ≠ 0 ∧ ‖(x*(1+z*x))⁻¹ + z - x⁻¹‖ * ε ≤ 2*‖z‖^2 := by
  have V : ‖z*x‖ ≤ 1/4 := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_right u (norm_nonneg x),v]
  have U : 1/2 ≤ ‖1+z*x‖ := by
    have H := norm_sub_norm_le (1:ℂ) (-(z*x))
    rw [sub_neg_eq_add,norm_neg,norm_one] at H
    linarith only [V,H]
  have T := (show (0:ℝ)<1/2 by norm_num).trans_le U
  have e := norm_pos_iff.mp T
  have H : (x*(1+z*x))⁻¹ + z - x⁻¹ = z^2*x/(1+z*x) := by
    have U : 1+x*z ≠ 0 := by rwa [mul_comm]
    field_simp [e,U]
    ring
  refine ⟨mul_ne_zero a e,?_⟩
  rw [H,norm_div,norm_mul,norm_pow,div_mul_eq_mul_div,div_le_iff₀ T]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_left U (sq_nonneg ‖z‖)]

public lemma increment (s : c ∉ attracting)
    (l : i ≤ j) (v : ‖offset c i j x‖*ε ≤ 1) (u : 4*‖weightAt c j‖ ≤ ε)
    (a : offset c i j x ≠ 0) :
    offset c i (j+1) x ≠ 0 ∧
      ‖(offset c i (j+1) x)⁻¹ + weightAt c j - (offset c i j x)⁻¹‖ * ε ≤
        2*‖weightAt c j‖^2 := by
  rw [offset_step s l]
  exact incremental v u a

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
