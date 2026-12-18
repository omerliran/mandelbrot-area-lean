module

public import MandelbrotArea.SpanStrip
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
# Uniform power loss for a prescribed increase of radius
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y v w t : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

namespace Span
variable {i₀ j₀ m l k : ℕ} {u η δ θ τ ρ σ : ℝ}

public lemma rad (d : 0 < ε) (e : ε ≤ 1/4) :
    Real.exp (ε/4) * (1+ε) ≤ 1+2*ε := by
  have v : 0 < 1-ε/4 := by linarith
  refine (mul_le_mul_of_nonneg_right (Real.exp_bound_div_one_sub_of_interval
    (by linarith : 0 ≤ ε/4) (by linarith)) (by positivity : 0 ≤ 1+ε)).trans ?_
  rw [one_div,inv_mul_le_iff₀ v]
  nlinarith

public lemma exponent (d : 0 < ε) (e : ε ≤ 1/4) (k₀ : 400 ≤ (k:ℝ)*ε)
    (m : 0 < u) (l : u ≤ 1/16) :
    (u^k)^(1-8/(ε/4+8)) * (8:ℝ)^(8/(ε/4+8)) ≤ u^10 := by
  have p : 0 < ε/4+8 := by positivity
  have a : ((12:ℕ):ℝ) ≤ (k:ℝ)*(1-8/(ε/4+8)) := by
    rw [mul_sub,← mul_div_assoc,le_sub_comm,div_le_iff₀ p]
    norm_num
    linarith only [k₀,e]
  have b : (u^k)^(1-8/(ε/4+8)) ≤ u^12 := by
    rw [← Real.rpow_natCast_mul m.le,← Real.rpow_natCast u 12]
    exact Real.rpow_le_rpow_of_exponent_ge m (by linarith) a
  have z : (8:ℝ)^(8/(ε/4+8)) ≤ 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (show 8/(ε/4+8) ≤ 1 from (div_le_one p).mpr (by linarith))
  refine (mul_le_mul b z (by positivity) (by positivity)).trans ?_
  have v := pow_le_pow_left₀ m.le l 2
  linarith only [mul_le_mul_of_nonneg_left v (pow_nonneg m.le 10),pow_pos m 10]

public theorem transfer (d : 0 < ε) (e : ε ≤ 1/4) (k₀ : 400 ≤ (k:ℝ)*ε)
    (m : 0 < u) (l : u ≤ 1/16)
    (p : 0 < r) (a : AnalyticOnNhd ℂ f (closedBall c ((1+2*ε)*r)))
    (h : ∀ x ∈ closedBall c ((1+2*ε)*r), ‖f x‖ ≤ 8)
    (s : ∀ x ∈ closedBall c (r/4), ‖f x‖ ≤ u^k)
    (b : dist t c ≤ (1+ε)*r) : ‖f t‖ ≤ u^10 := by
  have v : Real.exp (ε/4)*dist t c ≤ (1+2*ε)*r := by
    have z := mul_le_mul_of_nonneg_left b (Real.exp_pos (ε/4)).le
    rw [← mul_assoc] at z
    exact z.trans (mul_le_mul_of_nonneg_right (rad d e) p.le)
  have w : dist t c ≤ 2*r := by linarith only [b,mul_le_mul_of_nonneg_right e p.le,p]
  exact (strip p (by positivity) v w a h s).trans (exponent d e k₀ m l)

end Span

end
end MandelbrotArea.Periods.Ramified
