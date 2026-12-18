module

public import MandelbrotArea.ReciprocalAmple
public import MandelbrotArea.ReciprocalCoverage
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Positive tests against a complex second moment
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Renorm.RealBounds
variable {Y : ℕ → ℂ} {W : ℕ → ℝ}

public lemma estimate (h : Isolated a n R) (Y : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range n, coeff a i^2 * Y i‖ * R^2 ≤
      ‖dyn a n‖^2 * variation Y n := by
  have p := sq_pos_of_pos h.pos
  have j i (q : i ≤ n) := (le_div_iff₀ p).mpr (round_tail h q).2
  have k := moment_bound (a:=a) (m:=2) (n:=n) j Y
  rwa [div_mul_eq_mul_div,le_div_iff₀ p] at k

/-- The test vector can vary in time. It only has to give positive
projections, even when the unweighted second moment vanishes. -/
public theorem projection (h : Isolated a n R)
    (s : ∀ i < n, ‖coeff a i‖^2 * W i ≤ (coeff a i^2 * Y i).re) :
    (∑ i ∈ Finset.range n, ‖coeff a i‖^2 * W i) * R^2 ≤
      ‖dyn a n‖^2 * variation Y n := by
  refine le_trans ?_ (estimate h Y)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  exact Finset.sum_le_sum fun i m ↦ s i (Finset.mem_range.mp m)

public theorem phase_energy (h : Isolated a n R) :
    (∑ i ∈ Finset.range n, ‖coeff a i‖^2) * R^2 ≤
      variation (phase a) n * ‖dyn a n‖^2 := by
  rw [mul_comm (variation _ _)]
  simpa only [mul_one] using projection (W:=fun _ ↦ 1) (Y:=phase a) h
    (fun i _ ↦ by rw [phase_undo,Complex.ofReal_re,mul_one])

public theorem phase_test (h : Isolated a n R)
    (b : signedSum a n ≠ 0) (e : critical n a ≠ 0)
    (t : variation (phase a) n*‖critical n a‖^2 * fourth a n < R^2) :
    Return.Pass a n :=
  energy_test h (phase_energy h) b e t

@[expose] public def Projected (a : ℂ) (n : ℕ) :=
  signedSum a n ≠ 0 ∧ ∃ (R : ℝ) (Y : ℕ → ℂ) (W : ℕ → ℝ), Isolated a n R ∧
    (∀ i < n, W i ≠ 0 ∧ ‖coeff a i‖^2 * W i^2 ≤ (coeff a i^2 * Y i).re) ∧
    variation Y n * ‖critical n a‖^2 *
      (∑ i ∈ Finset.range n, (response a n i^2 / W i)^2) < R^2

public theorem Projected.pass (h : Projected a n) (e : critical n a ≠ 0) :
    Return.Pass a n := by
  obtain ⟨b,R,Y,W,u,v,t⟩ := h
  refine factored_test (A:=variation Y n) u (fun i ↦ ‖coeff a i‖ * W i)
    (fun i ↦ response a n i^2 / W i) ?_ ?_ b e t
  · intro i l
    rw [mul_assoc,mul_div_cancel₀ _ (v _ l).1]
  simp only [mul_pow]
  rw [mul_comm (variation Y n)]
  exact projection (W:=fun i ↦ W i^2) u fun i l ↦ (v i l).2

public theorem projected_coverage (h : InfiniteReturns c) (p : 0 < L)
    (s : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ Projected c n) : Ample c :=
  Return.from_returns p (s.mono fun n t ↦ ⟨t.2.pass (h.no_center n),t.1⟩)

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
