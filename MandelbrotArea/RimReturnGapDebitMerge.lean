module

public import MandelbrotArea.RimReturnGapDebitPair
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
# Exponential coalescence of all short preimages at an isolated entrance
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

public theorem Spacing.merge (sp : Spacing c n ρ) (s : c ∉ attracting)
    (d : 0 < r) (l : m ≤ n)
    (w : ∀ i, n-m ≤ i → i < n → ‖critical n c‖+r ≤ ‖critical i c‖)
    (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (b : ρ*‖dyn c n‖ ≤ A) (u : 0 ≤ L) (z : 1 ≤ C)
    (h : Gap.price * (A * (2112 * C * (Real.log (2*C) + L + 12))^k) < r)
    (i₀ : i < m) (j₀ : j < m) (X : (quad c)^[i] x = 0) (Y : (quad c)^[j] y = 0)
    (v : dist x c ≤ C*ρ) (q : dist y c ≤ C*ρ) :
    dist x y < Real.exp (-L)*ρ := by
  have p := sp.positive
  have U := one_pos.trans_le z
  have E := sp.distance _ (i₀.trans_le l) _ X
  have Z := p.trans_le E
  by_contra! y₀
  have V := (mul_pos (Real.exp_pos _) p).trans_le y₀
  have D : dist x y ≤ 2*C*ρ := by
    linarith only [dist_triangle_right x y c,v,q]
  have J := Real.one_le_exp_iff.mpr u
  have F : |Real.log (dist x c / dist x y)| ≤ Real.log (2*C) + L := by
    apply log_window V Z
    · apply le_trans _ y₀
      rw [show -(Real.log (2*C)+L) = -L+ -Real.log (2*C) by ring,Real.exp_add,
        Real.exp_neg (Real.log _),Real.exp_log (by positivity),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith only [v,mul_pos U p]
    rw [Real.exp_add,Real.exp_log (by positivity),mul_assoc]
    exact D.trans (mul_le_mul_of_nonneg_left
      (E.trans (le_mul_of_one_le_left Z.le J)) (by positivity))
  apply h.not_ge
  apply (sp.pair s d l w o a b i₀ j₀ X Y (dist_pos.mp V)).trans
  have K : 2112 * dist x c * (|Real.log (dist x c/dist x y)|+12)/ρ ≤
      2112*C*(Real.log (2*C) + L + 12) := by
    rw [div_le_iff₀ p, mul_right_comm (2112*C),mul_assoc 2112 C]
    gcongr
  have A₀ := (mul_nonneg p.le (norm_nonneg _)).trans b
  have G := Gap.price_pos
  gcongr

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
