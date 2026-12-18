module

public import MandelbrotArea.RimReturnGapChronologyAccount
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
# The late estimate survives every step of the pullback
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

@[expose] public def unit (c : ℂ) (n : ℕ) (B : ℝ) := ‖critical n c‖^2/B

public lemma unit_pos (s : c ∉ attracting) (b : 1 ≤ B) (n : ℕ) :
    0 < unit c n B := by
  have y := one_pos.trans_le b
  have l := norm_pos_iff.mpr (LocalSize.no_zero s n)
  unfold unit
  positivity

public structure Bound (c : ℂ) (n i : ℕ) (B R A τ : ℝ) (g F : ℂ → ℂ) : Prop where
  strip : Strip c n i R g
  cuts : Projection c (punctures c R (unit c n B) (n-i)) F
  size : ‖deriv F 0‖ ≤ A*unit c n B
  sum : (‖critical n c‖^2 * FoldScale.weight c i g) *
    Real.exp (expense A * ‖deriv F 0‖ / unit c n B) ≤ τ

namespace Bound

public lemma value (t : Bound c n i B R A τ g F)
    (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A) :
    ‖critical n c‖^2*FoldScale.weight c i g ≤ τ :=
  (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _))
    (Real.one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg (expense_pos a).le (norm_nonneg _)) (unit_pos s b n).le))).trans t.sum

public lemma derivative (t : Bound c n i B R A τ g F)
    (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A)
    (o : 64*τ < ‖critical n c‖*‖dyn c n‖) :
    64*‖critical n c‖ < ‖deriv (terminal c n i g) 0‖ := by
  have h := t.value s b a
  by_contra! q
  have y := mul_nonneg (norm_nonneg (critical n c)) (weight_nonneg c i g)
  rw [← t.strip.final_slope] at o
  linarith only [o,h,mul_le_mul_of_nonneg_right q y]

public theorem step (t : Bound c n (i+1) B R A τ g F)
    (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A) (p : 0 < R)
    (o : 64*τ < ‖critical n c‖*‖dyn c n‖) (h : Shielded c n B) :
    ∃ f G, Bound c n i B R A τ f G := by
  have l := t.strip.before
  have u := unit_pos s b n
  by_cases h₀ : c ∈ g '' Renorm.disk
  · obtain ⟨v,e,d⟩ := h₀
    obtain ⟨φ,E⟩ := bypass (t.strip.off_center s d) (mem_ball_zero_iff.mp e)
    obtain ⟨f,y,r⟩ := t.strip.cut e d E
    have m := cut_floor s b h t.strip p t.cuts a t.size e d
    have L := t.cuts.lower u (puncture_ball h b p (by omega))
    obtain ⟨G,P,W⟩ := t.strip.debit p u t.cuts L e d (t.derivative s b a o)
    refine ⟨f,G,y,P,?_,?_⟩
    · linarith only [W,mul_nonneg u.le (sq_nonneg (1-‖v‖)),t.size]
    exact (telescopes a u E m W (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _))
      (by rw [mul_assoc,r])).trans t.sum
  obtain ⟨f,y,w⟩ := t.strip.skip h₀
  refine ⟨f,F,y,?_,t.size,by rw [w]; exact t.sum⟩
  rw [show n-i = n-(i+1)+1 by omega]
  exact restrict t.cuts (next_subset _ _ _ _)

end Bound

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
