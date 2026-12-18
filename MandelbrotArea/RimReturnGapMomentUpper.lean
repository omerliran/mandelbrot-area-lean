module

public import MandelbrotArea.RimReturnGapMomentInput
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
# Every suffix slope is bounded by the reciprocal pullback radius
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

public theorem upper (s : c ∉ attracting) (h : Hit c n m R g v) (e : 0 < δ)
    (u : n-m ≤ q) (r : q ≤ n)
    (b : 16*squares c q n ≤ (δ^2 * ‖dyn c n‖ / R)^2) :
    (1-δ) * R * ‖tail c q n‖ < ‖dyn c n‖ := by
  by_contra! d
  have y := Signed.regular s n
  have K : tail c q n ≠ 0 := by
    intro E
    rw [E,norm_zero,mul_zero] at d
    exact (norm_pos_iff.mpr y).not_ge d
  have z := Complex.ofReal_ne_zero.mpr h.chart.pos.ne'
  let x := -dyn c n / ((R:ℂ) * tail c q n)
  have A : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr y) (mul_ne_zero z K)
  have T : ‖x‖ ≤ 1-δ := by
    unfold x
    rw [norm_div,norm_neg,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h.chart.pos,div_le_iff₀ (mul_pos h.chart.pos
        (norm_pos_iff.mpr K)),← mul_assoc]
    exact d
  apply away s h e u r T A b
  unfold x
  field_simp
  ring

public lemma sharp (z x : ℂ) (p : 0 < δ) (e : δ ≤ 1)
    (t : σ ∈ Ioc (0:ℝ) 1) (u : (1-δ)*‖x‖ ≤ ‖z‖)
    (l : ‖z+(σ:ℂ)*x‖ ≤ 2*δ^2*‖z‖) :
    (1-δ)*‖z+x‖ ≤ (δ+4*δ^2)*‖z‖ := by
  have J := norm_le_norm_sub_add z (-(σ:ℂ) * x)
  rw [neg_mul,sub_neg_eq_add,norm_neg,norm_mul (σ:ℂ),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos t.1] at J
  have H := norm_le_norm_sub_add (z+x) (z+(σ:ℂ)*x)
  rw [show z+x-(z+(σ:ℂ)*x) = ((1-σ:ℝ):ℂ)*x by push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2)] at H
  have K : ‖z+x‖ ≤ ‖x‖-‖z‖ + 4*δ^2*‖z‖ := by linarith only [J,H,l]
  linarith only [u,mul_le_mul_of_nonneg_left K (sub_nonneg.mpr e),
    mul_nonneg (pow_nonneg p.le 3) (norm_nonneg z)]

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
