module

public import MandelbrotArea.ReturnWidthTransfer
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
# At most one factor of two in one turn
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

/-- Uniform comparison for a full turn, independent of its
combinatorial length. -/
public theorem AtStage.turn_bound {l : ℕ} (a : AtStage S x ψ φ s G k (u+l))
    (t : AtStage T x ψ φ s G k u) (d : MarkedBlock r b m n x ψ φ s G k P)
    (b₀ : 2 ≤ m) (w : u+l ≤ 8*(m+1)) (q : l ≤ m+1) (i : Fin (m+1)) :
    S.width i ≤ 2 * T.width ⟨(i.val+l)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  have j : turns m i.val l ≤ 1 := by
    apply Nat.lt_succ_iff.mp
    rw [turns,Nat.div_lt_iff_lt_mul (Nat.succ_pos m)]
    split <;> omega
  refine (a.transfer t d b₀ w i).trans (mul_le_mul_of_nonneg_right ?_ (T.width_pos _).le)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
