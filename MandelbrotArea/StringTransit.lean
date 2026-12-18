module

public import MandelbrotArea.StringSquares
public import MandelbrotArea.CriticalCloseness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Expansion between visits to a central disk

The disk misses the earlier forward images of zero. A positive length
orbit segment ending in its interior therefore has a univalent inverse
whose image omits zero.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence Expansion

public lemma transfer_floor {x y : ℂ} (p : 0 < R) (v : 0 < k)
    (e : (quad c)^[k] x = y) (h : ∀ i < k, R ≤ dist (critical i c) y) :
    R ≤ 4 * ‖x‖ * ‖mulAt c x k‖ := by
  obtain ⟨g,d,t⟩ := Visits.land p e h
  have b : ‖deriv g 0‖ ≤ 4 * ‖x‖ := by
    by_contra! f
    have a : (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,t,dist_zero_left]
      linarith
    obtain ⟨w,m,q⟩ := koebe_quarter d.ana d.inj a
    have l := d.slope m
    rw [q,mulAt,precritical_zero v (show (quad c)^[0] 0 = 0 from rfl),
      norm_zero,zero_mul] at l
    exact p.ne l
  have g₀ := d.slope Charts.center_mem
  rw [t,mul_comm] at g₀
  exact g₀.ge.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public lemma deriv_step (l : i+k ≤ n) (m : w ∈ disk) :
    ‖mulAt c (G i w) k‖ * ‖deriv (G i) w‖ = ‖deriv (G (i+k)) w‖ := by
  have d := (state c (G i w) k).2.comp w (h.hol i (by omega) w m).differentiableAt.hasDerivAt
  have a := (h.hol _ l _ m).differentiableAt.hasDerivAt
  have v := congrArg norm (d.unique (a.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds m] with z hz using (h.iterate hz l).symm)))
  rwa [norm_mul] at v

public lemma transit (q : clearance c n R) (l : i < j) (b : j ≤ n) (p : ‖G j 0‖ < R) :
    (R-‖G j 0‖) * scale G i ≤ 4 * ‖G i 0‖ * scale G j := by
  have v : i+(j-i) ≤ n := by omega
  have e := (h.iterate Charts.center_mem v).symm
  rw [Nat.add_sub_of_le l.le] at e
  have d := transfer_floor (sub_pos.mpr p) (by omega : 0 < j-i) e (by
    intro k m
    rw [dist_eq_norm]
    exact (sub_le_sub (q k (by omega)) le_rfl).trans (norm_sub_norm_le _ _))
  have a := h.deriv_step v Charts.center_mem
  rw [Nat.add_sub_of_le l.le] at a
  unfold scale
  rw [← a,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (norm_nonneg _)

public lemma near (q : clearance c n R) (p : 0 < R) (l : i < j) (b : j ≤ n)
    (u : ‖G i 0‖ ≤ R/16) (v : ‖G j 0‖ ≤ R/16) :
    3*scale G i ≤ scale G j := by
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [h.transit q l b (by linarith),
    mul_le_mul_of_nonneg_right v (h.positive (l.le.trans b)).le,
    mul_le_mul_of_nonneg_right u (h.positive b).le,
    mul_pos p (h.positive (l.le.trans b))]

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
