module

public import MandelbrotArea.SmallChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Transport through a string of univalent disks

Express a perturbation in the translated charts Gᵢ + sᵢ. The
coordinate changes measure exactly one residual and the interaction
between the translation and the variable part of the chart.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

public structure StringOfDisks (c : ℂ) (n : ℕ) (G : ℕ → ℂ → ℂ) : Prop where
  hol : ∀ i ≤ n, AnalyticOnNhd ℂ (G i) disk
  inj : ∀ i ≤ n, InjOn (G i) disk
  step : ∀ i < n, ∀ z ∈ disk, G (i+1) z = quad c (G i z)
  final : G n 0 = 0

@[expose] public def scale (G : ℕ → ℂ → ℂ) (i : ℕ) : ℝ := ‖deriv (G i) 0‖

@[expose] public def residual (a : ℂ) (G : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (i : ℕ) : ℂ :=
  quad a (G i 0 + s i) - G (i+1) 0 - s (i+1)

@[expose] public def charge (r : ℝ) (a : ℂ) (G : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (i : ℕ) : ℝ :=
  4*(‖residual a G s i‖ + 4*r*scale G i*‖s i‖) / scale G (i+1)

@[expose] public def spent (r : ℝ) (a : ℂ) (G : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, charge r a G s j

public lemma spent_mono (hr : 0 < r) (a : ℂ) (G : ℕ → ℂ → ℂ) (s : ℕ → ℂ) :
    Monotone (spent r a G s) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [spent,spent,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (by unfold charge scale; positivity)

public theorem size {f : ℂ → ℂ} (b : AnalyticOnNhd ℂ f disk) (l : InjOn f disk)
    (hr : r ≤ 1/8) (d : ‖w‖ ≤ 5*r/4) : ‖f w-f 0‖ ≤ 2*r*‖deriv f 0‖ := by
  have t : ‖w‖ ≤ 1/6 := by linarith
  have e : ‖w‖ < 1 := by linarith
  have u : (5/6:ℝ)^2 ≤ (1-‖w‖)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  refine (Univalent.growth b l e).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr e)),mul_comm (2*r),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_nonneg w
  linarith [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ r)]

public lemma slide {f : ℂ → ℂ} (b : AnalyticOnNhd ℂ f disk) (l : InjOn f disk)
    {d : ℝ} (h : 0 ≤ d) (k : ‖w‖+d ≤ 1/4) (m : 4*‖z‖ ≤ d*‖deriv f 0‖) :
    ∃ x : ℂ, ‖x-w‖ ≤ d ∧ f x = f w+z := by
  by_cases e : z = 0
  · exact ⟨w,by simpa using h,by simp [e]⟩
  have u := norm_pos_iff.mpr e
  exact chart_shift_dist b l h k (by linarith)

end
end MandelbrotArea.Rigidity.Moving
