module

public import MandelbrotArea.SurgeryFlightCutSize
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Source cancellation on a clear disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b' : ℕ → ℂ} {d θ η ρ : ℝ}

namespace Window
variable (h : Window c q r)
include h

/- Use QuadCutRatio.quotient with the local derivative control on the clear disk. -/
public lemma source_ratio_to (en : n ≤ q) (v : z ≠ 0) (q : ‖z‖ ≤ r) :
    ‖1 - (z^2*mulAt c (quad c z) n / ((quad c)^[n] (quad c z)-critical n c))^2‖ ≤
      24 * (‖z‖^2 / (2*r^2)) := by
  have p := h.pos
  have l := pow_le_pow_left₀ (norm_nonneg _) q 2
  have a : dist (quad c z) c = ‖z‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  have j : dist (quad c z) c < 6*r^2 := by linarith only [a,l,h.clear.pos]
  have s : 3*dist (quad c z) c ≤ (‖z‖^2 / (2*r^2))*(6*r^2) := by
    rw [a,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have yy := (h.control en).slow_deriv j s
  have y := (h.control en).slow_image j s
  rw [quad,add_sub_cancel_right,norm_pow] at y
  refine Cutoff.quotient (w:=dyn c n*z^2) (by positivity) ?_
    (mul_ne_zero (h.regular en) (pow_ne_zero _ v)) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    linarith only [l]
  · rw [mul_comm (z^2),← sub_mul,norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right yy (norm_nonneg _)
  · rw [norm_mul,norm_pow,← mul_assoc]
    exact y

public lemma initial_bound_to (en : n ≤ q) (z : ℂ) : ‖2/z^2 - start c n r z‖ ≤ 24/r^2 := by
  have p := h.pos
  by_cases v : z = 0
  · rw [v,Cutoff.start]
    simp
    positivity
  have x := norm_pos_iff.mpr v
  by_cases q : ‖z‖ ≤ r
  · have e : quad c z ∈ patch c 0 r := by
      rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ x.le q _
    rw [Cutoff.start,Cutoff.principal,indicator_of_mem e,Nat.sub_zero,(state _ _ _).2.deriv]
    change ‖2/z^2 - 2*z^2 * (mulAt c (quad c z) n / _)^2‖ ≤ _
    have m (y u : ℂ) : 2/z^2 - 2*z^2 * (y/u)^2 = 2/z^2 * (1-(z^2*y/u)^2) := by
      rw [mul_div_assoc,mul_pow]
      field_simp
    rw [m,norm_mul,norm_div,norm_pow,Complex.norm_two]
    apply (mul_le_mul_of_nonneg_left (h.source_ratio_to en v q) (by positivity)).trans
    exact le_of_eq (by field_simp)
  · have e : quad c z ∉ patch c 0 r := by
      rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact not_le.mpr (pow_lt_pow_left₀ (lt_of_not_ge q) p.le (by decide))
    rw [Cutoff.start,Cutoff.principal,indicator_of_notMem e,mul_zero,sub_zero,
      norm_div,norm_pow,Complex.norm_two]
    have l := le_of_not_ge q
    gcongr
    norm_num

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
