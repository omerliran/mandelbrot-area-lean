module

public import MandelbrotArea.StripEndStage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Choosing the accuracy before selecting a return block
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}
variable {ε : ℝ}

/-- Fix the target fraction of the height before choosing a block.
The same admissible accuracy works at all labels and all stages. -/
public theorem choose_clearance (b : Sizes) (h : 0 < ε) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r ≤ 1/2 ∧
      ∀ {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ},
      Windows.Block r b m n x ψ φ s G k → 2 ≤ m →
      ∀ {u : ℕ}, u ≤ 8*(m+1) → ∀ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k u →
      ∀ i, a*S.width i ≤ ε ∧ 4*(a*S.width i) ≤ 1 ∧
        Windows.piece m x ψ φ s G i.val k ⊆ S.pool i (a*S.width i) := by
  let H := annularHeight (b.r^2)
  have q : 0 < H := annular_pos (pow_pos b.inner 2)
    (pow_lt_one₀ b.inner.le b.upper (by decide))
  obtain ⟨a,p,c⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (lt_min (div_pos q (by norm_num : (0:ℝ) < 4)) (mul_pos h q)))
  obtain ⟨l,v⟩ := lt_min_iff.mp c
  obtain ⟨e,g⟩ := lt_min_iff.mp v
  have d : 4*a ≤ H := by linarith
  obtain ⟨N,k⟩ := exists_nat_ge (3/a)
  refine ⟨a,clearance N,p,clearance_pos N,clearance_half N,?_⟩
  intro m n k₀ x ψ φ s G b₀ p₀ u t S w i
  have j := w.initial_width b₀ p₀ t i
  have pos := (S.width_pos i).le
  refine ⟨?_,?_,w.contained b₀ p₀ t p l.le d ((div_le_iff₀ p).mp k) le_rfl i⟩
  · calc
      a*S.width i ≤ (ε*H)*S.width i := mul_le_mul_of_nonneg_right g.le pos
      _ ≤ ε := by rw [mul_assoc]; exact mul_le_of_le_one_right h.le j
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right d pos).trans j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
